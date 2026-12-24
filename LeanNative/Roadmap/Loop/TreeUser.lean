import LeanNative.Roadmap.Loop.TreeWalkAll

/-!
# A user's function on trees, and the walk that computes it

`Is tree f s`: `f` swaps the children of the constructors in `s.swaps` and rewrites the data of each leaf with `s.data`.
Such functions are closed under composition and repetition, so many passes are one walk. If at the end no children are
swapped, the emitted functions of `TreeDesc.lean` compute `f`: `user_tree`.

The driver (`Driver/TreeRule.lean`) builds, for each function, a proof of `Is tree f s` from these lemmas.
-/

namespace LeanNative.Loop.Tree.Two.Checked

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr)

/-- Swap the children of the constructors `k` with bit `k` in `sw`, and rewrite the leaves. -/
def pass (sw : Nat) (es : List (Exp .i32)) : Tree → Tree
  | .leaf v => .leaf (evalL es v)
  | .node k l r => bif sw.testBit k.toNat then .node k (pass sw es r) (pass sw es l) else .node k (pass sw es l) (pass sw es r)

theorem pass_pass (sw sw' : Nat) (es es' : List (Exp .i32)) (t : Tree) :
    pass sw' es' (pass sw es t) = pass (sw ^^^ sw') (es ++ es') t := by
  induction t with
  | leaf v => exact congrArg Tree.leaf List.foldl_append.symm
  | node k l r hl hr =>
    simp only [pass, Nat.testBit_xor]
    cases h : sw.testBit k.toNat <;> cases h' : sw'.testBit k.toNat <;>
      simp only [Bool.cond_true, Bool.cond_false, pass, h', hl, hr] <;> rfl

theorem pass_none (es : List (Exp .i32)) (t : Tree) : pass 0 es t = t.map (evalL es) := by
  induction t with
  | leaf v => rfl
  | node k l r hl hr => simp [pass, Tree.map, hl, hr]

theorem pass_id (t : Tree) : pass 0 [] t = t := by
  induction t with
  | leaf v => rfl
  | node k l r hl hr => simp [pass, hl, hr]

structure Pass where
  swaps : Nat
  data : List (Exp .i32)

def Pass.then (s s' : Pass) : Pass := ⟨s.swaps ^^^ s'.swaps, s.data ++ s'.data⟩

def Pass.times (s : Pass) : Nat → Pass
  | 0 => ⟨0, []⟩
  | k + 1 => (s.times k).then s

variable {U : Type} {tree : U → Tree}

/-- `f` is this pass, seen on the trees. -/
def Is (tree : U → Tree) (f : U → U) (s : Pass) : Prop := ∀ x, tree (f x) = pass s.swaps s.data (tree x)

theorem Is.id : Is tree (fun x => x) ⟨0, []⟩ := fun _ => (pass_id _).symm

theorem Is.comp {f g : U → U} {s s' : Pass} (hf : Is tree f s) (hg : Is tree g s') : Is tree (fun x => g (f x)) (s.then s') :=
  fun x => by rw [hg, hf, pass_pass]; rfl

theorem Is.fold {f : U → U} {s : Pass} (hf : Is tree f s) (k : Nat) :
    Is tree (Nat.fold k fun _ _ t => f t) (s.times k) := by
  induction k with
  | zero => exact .id
  | succ k ih => intro x; rw [Nat.fold_succ]; exact ih.comp hf x

/-- The emitted function `w.top` in the module `M` computes `f`. It is called with one reference to the tree at the address `p`,
whose objects may be shared with each other and with other trees; `H` are the other references that the program holds, `L` lists
the objects.
* If no count in the tree is negative (no object belongs to several threads), it returns a reference `r` to the tree `f x`. By `Done`,
  each other reference stands for the tree it stood for, the counts are again the numbers of references, and nothing outside
  the objects `L` has changed; each new object has its size in the header (`Sized`), and the headers of old objects change
  only in the count (`Hdr`).
* Else the call is the call of the function that Lean compiled, with the same argument in the same state.

Assumed:
* `Makes A mkBytes 1 248 1`: what the runtime does when it makes an empty byte array (`Runtime.bytes` of `WrapRuntime.lean`);
* `Heap`: the memory is well formed, a positive count is the number of references to the object, and referenced objects are allocated;
* `Den false`: the tree at `p` is `tree x`;
* `A.Room`: there is room for one new object for each constructor of the tree. -/
def ComputesTree (tree : U → Tree) (f : U → U) (w : Walk) : Prop :=
  ∀ (M : LLVMModule) (A : Allocator), w.placed M = true → Makes A mkBytes 1 248 1 →
    ∀ (st : ExecState) (L : List Slot) (H : List Ptr) (R : Nat) (x : U) (p : Ptr),
      Heap st.mem L (p :: H) → Den false L (tree x) p → A.Room (R + 56 * size (tree x)) st.mem →
      (Den true L (tree x) p → ∃ r m' L',
        (∀ dst, Calls M A.oracle st (some dst) ptrTy w.top [.ptr p] (bindReg { st with mem := m' } dst (.ptr r))) ∧
        Done A st.mem L H p (tree (f x)) R m' L' r) ∧
      (¬ Den true L (tree x) p → Leads M A.oracle st w.top [.ptr p] w.old [.ptr p])

theorem user_tree (tree : U → Tree) (f : U → U) (w : Walk) (h : Is tree f ⟨0, w.data⟩) : ComputesTree tree f w := by
  intro M A hp mk st L H R x p hh hd room
  rw [show tree (f x) = (tree x).map w.g from (h x).trans (pass_none _ _)]
  exact walk_ok mk (Walk.placed_links hp) st hh hd room

/-- `ComputesTree` for the name `top` and any names of the other functions. -/
def ComputesTrees (tree : U → Tree) (f : U → U) (top : GlobalSym) (data : List (Exp .i32)) : Prop :=
  ∀ check own copy share old, ComputesTree tree f ⟨top, check, own, copy, share, old, data⟩

theorem user_trees (tree : U → Tree) (f : U → U) (top : GlobalSym) (data : List (Exp .i32)) (h : Is tree f ⟨0, data⟩) :
    ComputesTrees tree f top data := fun check own copy share old => user_tree tree f ⟨top, check, own, copy, share, old, data⟩ h

/-! ## Data

The operations of `UInt32` are those of the expressions. `Data e f`: the expression `e` with the variable 0 is `f`. -/

def Data (f : UInt32 → UInt32) (e : Exp .i32) : Prop := ∀ v, (f v).toBitVec = e.eval (Env.set [] (.i32, 0) v.toBitVec)

namespace Data

variable {f g : UInt32 → UInt32} {a b : Exp .i32}

theorem var : Data (fun v => v) (.var 0) := fun _ => rfl
theorem lit (n : BitVec 32) : Data (fun _ => ⟨n⟩) (.lit n) := fun _ => rfl

theorem bin {F : UInt32 → UInt32 → UInt32} {op : BinOp} (h : ∀ x y, (F x y).toBitVec = op.eval x.toBitVec y.toBitVec)
    (hf : Data f a) (hg : Data g b) : Data (fun v => F (f v) (g v)) (.bin op a b) := fun v =>
  (h _ _).trans (by rw [hf v, hg v]; rfl)

theorem add (hf : Data f a) (hg : Data g b) : Data (fun v => f v + g v) (.bin .add a b) :=
  bin (F := (· + ·)) (fun _ _ => rfl) hf hg
theorem sub (hf : Data f a) (hg : Data g b) : Data (fun v => f v - g v) (.bin .sub a b) :=
  bin (F := (· - ·)) (fun _ _ => rfl) hf hg
theorem mul (hf : Data f a) (hg : Data g b) : Data (fun v => f v * g v) (.bin .mul a b) :=
  bin (F := (· * ·)) (fun _ _ => rfl) hf hg
theorem div (hf : Data f a) (hg : Data g b) : Data (fun v => f v / g v) (.bin .udiv a b) :=
  bin (F := (· / ·)) (fun _ _ => rfl) hf hg
theorem mod (hf : Data f a) (hg : Data g b) : Data (fun v => f v % g v) (.bin .urem a b) :=
  bin (F := (· % ·)) (fun _ _ => rfl) hf hg
theorem and (hf : Data f a) (hg : Data g b) : Data (fun v => f v &&& g v) (.bin .and_ a b) :=
  bin (F := (· &&& ·)) (fun _ _ => rfl) hf hg
theorem or (hf : Data f a) (hg : Data g b) : Data (fun v => f v ||| g v) (.bin .or_ a b) :=
  bin (F := (· ||| ·)) (fun _ _ => rfl) hf hg
theorem xor (hf : Data f a) (hg : Data g b) : Data (fun v => f v ^^^ g v) (.bin .xor a b) :=
  bin (F := (· ^^^ ·)) (fun _ _ => rfl) hf hg
theorem shl (hf : Data f a) (hg : Data g b) : Data (fun v => f v <<< g v) (.bin .shl a b) :=
  bin (F := (· <<< ·)) (fun _ _ => by simp [BinOp.eval, UInt32.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.toNat_umod]) hf hg
theorem shr (hf : Data f a) (hg : Data g b) : Data (fun v => f v >>> g v) (.bin .lshr a b) :=
  bin (F := (· >>> ·)) (fun _ _ => by simp [BinOp.eval, UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.toNat_umod]) hf hg
theorem not (hf : Data f a) : Data (fun v => ~~~ f v) (.bin .xor a (.lit 0xffffffff#32)) :=
  fun v => (congrArg BitVec.not (hf v)).trans (BitVec.xor_allOnes (w := 32)).symm

theorem neg (hf : Data f a) : Data (fun v => - f v) (.bin .sub (.lit 0#32) a) :=
  fun v => (congrArg BitVec.neg (hf v)).trans (BitVec.zero_sub (n := 32) _).symm

/-- A leaf in the proof about one pass. -/
theorem leaf (h : Data f a) (v : UInt32) (sw : Nat) : Tree.leaf (f v).toBitVec = pass sw [a] (.leaf v.toBitVec) :=
  congrArg Tree.leaf (h v)

end Data

/-- A constructor with two children in the proof about one pass. -/
theorem keep_node {sw : Nat} {es : List (Exp .i32)} (k : BitVec 8) {l r l' r' : Tree} (hk : sw.testBit k.toNat = false)
    (hl : l' = pass sw es l) (hr : r' = pass sw es r) : Tree.node k l' r' = pass sw es (.node k l r) := by
  rw [pass, hk, hl, hr]; rfl

theorem swap_node {sw : Nat} {es : List (Exp .i32)} (k : BitVec 8) {l r l' r' : Tree} (hk : sw.testBit k.toNat = true)
    (hl : l' = pass sw es l) (hr : r' = pass sw es r) : Tree.node k r' l' = pass sw es (.node k l r) := by
  rw [pass, hk, hl, hr]; rfl

end LeanNative.Loop.Tree.Two.Checked
