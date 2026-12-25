import LeanNative.Proofs.Par.LL.Peel

/-!
# The blocks of the parent, in full

`stage` lists the blocks that collect the chunks, `startC` the instructions that start them.
`collect_code` and `start_code` show that the code generator emits exactly these.
-/

set_option autoImplicit false

namespace ThreadRules.LL

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Proofs.Lowering.LowerSim LeanNative.Proofs.Lowering

/-- Registers of chunk `j`: the cell, the object with the arguments, the status of the start. `b` is the first
free number behind the code before the chunks. -/
def cR (b j : Nat) : RegName := varReg (V j 1) (b + 3 * j)
def aR (b j : Nat) : RegName := varReg (V j 2) (b + 3 * j + 1)
def sR (b j : Nat) : RegName := varReg (V j 3) (b + 3 * j + 2)

/-- Start chunk `j`. `xs` are the words behind n, w and j. -/
def startI (b : Nat) (sp : String) (nO wO zO : Operand) (xs : List Operand) (j : Nat) : List LLVMInstr :=
  allocI (cR b j) 16 :: setI (cR b j) 0 zO :: setI (cR b j) 8 zO ::
   allocI (aR b j) (24 + 8 * xs.length) :: setI (aR b j) 0 nO :: setI (aR b j) 8 wO :: setI (aR b j) 16 (.constInt .i64 (BitVec.ofNat 64 j)) ::
   (xs.zipIdx.map (fun p => setI (aR b j) (24 + 8 * p.2) p.1) ++
    [.call (some (sR b j)) (.int .i32) sp [(.ptr 0, .reg (cR b j)), (.ptr 0, .reg (aR b j))]])

def startC (b : Nat) (sp : String) (nO wO zO : Operand) (xs : List Operand) : Nat → Nat → List LLVMInstr
  | 0, _ => []
  | n + 1, i => startI b sp nO wO zO xs i ++ startC b sp nO wO zO xs n (i + 1)

def testB (b : Nat) (lbl : BlockLabel) (phis : List PhiNode) (acc : List LLVMInstr) (k t : Nat) : LLVMBlock :=
  { label := lbl, phis, body := acc ++ [.icmp (tmpReg t) .eq (.int .i32) (.reg (sR b k)) (.constInt .i32 0)],
    term := .condBr (.reg (tmpReg t)) (blkLabel (2 * k + 2)) (blkLabel (2 * k + 2 + 1)) }
def hitB (b : Nat) (jn : String) (k t : Nat) : LLVMBlock :=
  { label := blkLabel (2 * k + 2), phis := [],
    body := [.call (some (varReg (V k 6) (t + 1))) (.int .i32) jn [(.ptr 0, .reg (cR b k))], getAt (varReg (V k 7) (t + 2)) (cR b k) 8],
    term := .br (jpLabel k) }
def missB (b : Nat) (wk : String) (k t : Nat) : LLVMBlock :=
  { label := blkLabel (2 * k + 2 + 1), phis := [],
    body := [.call (some (varReg (V k 8) (t + 3))) (.int .i64) wk [(.ptr 0, .reg (aR b k))]], term := .br (jpLabel k) }
def freeI (b k : Nat) : List LLVMInstr := [decI (cR b k), decI (aR b k)]
def phiOf (k t : Nat) : List PhiNode :=
  [{ dst := jpPhiReg k (V k 4), ty := .int .i64,
     incomings := [(.reg (varReg (V k 7) (t + 2)), blkLabel (2 * k + 2)), (.reg (varReg (V k 8) (t + 3)), blkLabel (2 * k + 2 + 1))] }]

/-- The blocks that collect the chunks from `k` on, one for each link, and return the result. -/
def stage (b : Nat) (jn wk : String) (ph : Nat → Nat → List PhiNode) (rt : LLVMType) (E : Last) :
    List Link → Nat → Nat → BlockLabel → List PhiNode → List LLVMInstr → Operand → List LLVMBlock
  | [], _, _, lbl, phis, acc, _ => [{ label := lbl, phis, body := acc ++ E.ins, term := .ret (some (rt, E.o)) }]
  | L :: Ls, k, t, lbl, phis, acc, _ =>
    testB b lbl phis acc k t :: hitB b jn k t :: missB b wk k t ::
      stage b jn wk ph rt E Ls (k + 1) L.t (jpLabel k) (ph k t) (freeI b k ++ L.ins) L.o

/-- The links from chunk `k` on compute the joins of `p`, and `E` the result. -/
def Links (p : Plan) (W : Nat) (nO wO : Operand) (E : Last) : List Link → Nat → Nat → Operand → Prop
  | [], _, _, o => LastOk p o E
  | L :: Ls, k, t, o => LinkOk p W nO wO k (t + 4) o L ∧ Links p W nO wO E Ls (k + 1) L.t L.o

/-- What the generator recorded about the join point of chunk `u`. -/
structure IsJp (J : JPInfo) (u t : Nat) : Prop where
  uid : J.uid = u
  params : J.params = [{ id := V u 4, ty := i64 }]
  inc : J.incoming = [(blkLabel (2 * u + 2), [.reg (varReg (V u 7) (t + 2))]), (blkLabel (2 * u + 2 + 1), [.reg (varReg (V u 8) (t + 3))])]
  back : J.backedge = []

def Joins : List Link → Nat → Nat → List JPInfo → Prop
  | [], _, _, l => l = []
  | L :: Ls, k, t, l => ∃ J l', l = J :: l' ∧ IsJp J k t ∧ Joins Ls (k + 1) L.t l'

/-- The counters and flags when the parent reaches chunk `k`. -/
structure At (st : LowerState) (k t : Nat) : Prop where
  uid : st.nextJpUid = k
  tmp : st.nextTmp = t
  blk : st.nextBlk = 2 * k + 2
  arm : st.armCountdown = false
  watch : st.countdownUid = none
  fast : st.fastArmUid = none
  jps : ∀ J ∈ st.allJps, J.uid < k ∧ J.elaborated = true

/-- The variables of the chunks `k, .., k + n - 1`. -/
def Chunks (b : Nat) (st : LowerState) (k n : Nat) : Prop := ∀ j, k ≤ j → j < k + n →
  st.lookupVar? (V j 1) = some (.obj, .reg (cR b j)) ∧ st.lookupVar? (V j 2) = some (.obj, .reg (aR b j)) ∧
  st.lookupVar? (V j 3) = some (.scalar .i32, .reg (sR b j))

/-- The state in which the join point of chunk `k` is lowered. -/
def inJp (st : LowerState) (old : List JPInfo) (J : JPInfo) (k x : Nat) : LowerState :=
  { st with allJps := old ++ [{ J with elaborated := true }], varTys := J.capVars, varOps := J.capOps,
            activeJps := J.capActiveJps, countdownUid := none, fastArmUid := none }.bindVar x i64 (.reg (jpPhiReg k x))

theorem drain_one {ty : LLVMType} {s s2 : LowerState} {old : List JPInfo} {J : JPInfo} {k x B C : Nat}
    (hj : s.allJps = old ++ [J]) (ho : ∀ I ∈ old, I.uid < k ∧ I.elaborated = true) (hu : J.uid = k)
    (hp : J.params = [{ id := x, ty := i64 }]) (hi : J.incoming.isEmpty = false) (he : J.elaborated = false) (hf : s.fastArmUid = none)
    (h : drainDeferredJPs ty B C s = some s2) :
    ∃ s3 B', lowerCodeCFG ty C (jpLabel k) [] [] (inJp s old J k x) J.body = some s3 ∧
      drainDeferredJPs ty B' C s3 = some s2 := by
  obtain ⟨u, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := J
  dsimp only at hu hp hi he
  subst hu hp he
  cases B with
  | zero => simp [drainDeferredJPs] at h
  | succ B =>
    have h0 : old.find? (fun I => !I.incoming.isEmpty && !I.elaborated) = none := by
      rw [List.find?_eq_none]; intro I hI; simp [(ho I hI).2]
    have h1 : s.allJps.find? (fun I => !I.incoming.isEmpty && !I.elaborated) = some ⟨u, a1, [{ id := x, ty := i64 }], a3, a4, a5, a6, a7, a8, false⟩ := by
      rw [hj, List.find?_append, h0]; simp [hi]
    have hm : old.map (fun I => if (I.uid == u) = true then { I with elaborated := true } else I) = old := by
      conv => rhs; rw [← List.map_id old]
      refine List.map_congr_left fun I hI => ?_
      have := (ho I hI).1
      rw [ite_eq_right (by simp only [beq_iff_eq]; omega)]; rfl
    simp only [drainDeferredJPs, h1] at h
    rw [hj, List.map_append, hm] at h
    simp [countdownWatch, hf, Option.bind_eq_some_iff] at h
    obtain ⟨s3, h2, h3⟩ := h
    exact ⟨s3, B, h2, h3⟩

theorem args_one {st : LowerState} {v : VarId} {t : LNIRType} {o : Operand} (h : st.lookupVar? v = some (t, o)) :
    [v].mapM (fun v => (st.lookupVar? v).map fun p => (llvmTypeOfLNIR p.1, p.2)) = some [(llvmTypeOfLNIR t, o)] := by
  simp [List.mapM_cons, h]
theorem args_two {st : LowerState} {v v' : VarId} {t t' : LNIRType} {o o' : Operand} (h : st.lookupVar? v = some (t, o)) (h' : st.lookupVar? v' = some (t', o')) :
    [v, v'].mapM (fun v => (st.lookupVar? v).map fun p => (llvmTypeOfLNIR p.1, p.2)) = some [(llvmTypeOfLNIR t, o), (llvmTypeOfLNIR t', o')] := by
  simp [List.mapM_cons, h, h']

theorem V_ne {k j a b : Nat} (h : a ≠ b) (ha : a < 10) (hb : b < 10) : V k a ≠ V j b := by
  have : 256 * (k + 1) + a ≠ 256 * (j + 1) + b := by omega
  exact this
theorem V_ne' {k j a b : Nat} (h : k ≠ j) (ha : a < 10) (hb : b < 10) : V k a ≠ V j b := by
  have : 256 * (k + 1) + a ≠ 256 * (j + 1) + b := by omega
  exact this

/-- Lookup in the two lists of a state. -/
def lk (vt : List (VarId × LNIRType)) (vo : List (VarId × Operand)) (x : VarId) : Option (LNIRType × Operand) :=
  match vt.find? (·.1 == x), vo.find? (·.1 == x) with
  | some (_, ty), some (_, op) => some (ty, op)
  | _, _ => none
theorem lk_ne {vt : List (VarId × LNIRType)} {vo : List (VarId × Operand)} {x y : VarId} {t : LNIRType} {o : Operand} (h : y ≠ x) :
    lk ((x, t) :: vt) ((x, o) :: vo) y = lk vt vo y := by
  have : (x == y) = false := beq_eq_false_iff_ne.mpr h.symm
  simp only [lk, List.find?_cons, this]
theorem lk_eq {vt : List (VarId × LNIRType)} {vo : List (VarId × Operand)} {x : VarId} {t : LNIRType} {o : Operand} :
    lk ((x, t) :: vt) ((x, o) :: vo) x = some (t, o) := by
  simp only [lk, List.find?_cons, beq_self_eq_true]

/-- Write the state of the generator as one record. -/
macro "flat" "at" h:ident : tactic =>
  `(tactic| dsimp only [LowerState.bindVar, LowerState.addBlock, forked, scope, withJp, inJp, pend] at $h:ident)

theorem collect_code (p : Plan) (W : Nat) (d : Decl) (b : Nat) {nO wO : Operand} (hw : p.finish.wf [] false true = true) (hf : p.finish.fresh < 249) :
    ∀ (n k t : Nat) {lbl : BlockLabel} {acc : List LLVMInstr} {st s1 s2 : LowerState} {x : Nat} {o : Operand} {F B C : Nat},
    (∀ j, k ≤ j → j < k + n → (p.join (chunkLenExp W j)).wf [.u64, .u64] true true = true ∧ (p.join (chunkLenExp W j)).fresh ≤ 247) →
    At st k t → Chunks b st k n → Look st i64 0 nO → Look st i64 1 wO → Look st i64 x o → x < 256 * (k + 1) → (x < 7 ∨ 256 ≤ x) →
    lowerCodeCFG (.int (intWidthOfScalar (scal p))) F lbl [] acc st (collectAll p d W (List.range' k n) x) = some s1 →
    drainDeferredJPs (.int (intWidthOfScalar (scal p))) B C s1 = some s2 →
    ∃ Ls E, Ls.length = n ∧ Links p W nO wO E Ls k t o ∧
    s2.blocks = st.blocks ++ stage b "thread_join" d.name (fun _ _ => []) (.int (intWidthOfScalar (scal p))) E Ls k t lbl [] acc o ∧
      ∃ l, s2.allJps = st.allJps ++ l ∧ Joins Ls k t l := by
  intro n
  induction n with
  | zero =>
    intro k t lbl acc st s1 s2 x o F B C _ ha _ _ _ hx _ hs h1 h2
    obtain ⟨E, st1, rfl, O, _, ok⟩ := peel_last (iv := 2) (c := 7) hw hx (by omega) h1
    obtain rfl := drain_done (s := st1.addBlock _) (fun J hJ => (ha.jps J (O.jps ▸ hJ)).2) h2
    exact ⟨[], E, rfl, ok, by simp only [LowerState.addBlock, O.blocks]; rfl, [], by simp [LowerState.addBlock, O.jps], rfl⟩
  | succ n ih =>
    intro k t lbl acc st s1 s2 x o F B C hq ha hc h0 h1' hx hlt hs h1 h2
    obtain ⟨q1, q2⟩ := hq k (Nat.le_refl _) (by omega)
    obtain ⟨c1, c2, c3⟩ := hc k (Nat.le_refl _) (by omega)
    obtain ⟨vt, vo, act, jps, bls, ex, ls, es, nt, nb, nj, ar, cw, fa⟩ := st
    obtain ⟨e1, e2, e3, e4, e5, e6, hj⟩ := ha
    dsimp only at e1 e2 e3 e4 e5 e6 hj
    subst e1 e2 e3 e4 e5 e6
    rw [List.range'_succ] at h1
    unfold collectAll at h1
    obtain ⟨F, h1⟩ := peel_jp rfl rfl h1
    generalize hb : (Code.rcDec (V nj 1) 1 <| .rcDec (V nj 2) 1 <| (p.join (chunkLenExp W nj)).code (V nj 4) x (V nj 9) fun s _ =>
      collectAll p d W (List.range' (nj + 1) n) s) = body at h1
    flat at h1
    replace c1 : lk vt vo (V nj 1) = _ := c1
    replace c2 : lk vt vo (V nj 2) = _ := c2
    replace c3 : lk vt vo (V nj 3) = _ := c3
    obtain ⟨F1, F2, s5, hA, hD⟩ := (fun hx => peel_cases (o := .reg (sR b nj)) hx h1) c3
    flat at hA
    obtain ⟨_, e1, hA⟩ := (fun hx => peel_call (args_one (t := .obj) (o := .reg (cR b nj)) hx) hA) c1
    flat at hA
    obtain ⟨_, e2, hA⟩ := (fun hx => peel_get (r := cR b nj) hx (by decide) hA) ((lk_ne (V_ne (by decide) (by decide) (by decide))).trans c1)
    flat at hA
    replace hA := (fun hy => peel_jmp (k := nj) (x := V nj 4) (o := .reg (varReg (V nj 7) (nt + 2))) (old := jps) rfl rfl
      (fun I hI => (hj I hI).1) rfl rfl rfl hy hA) lk_eq
    flat at hA
    subst hA
    flat at hD
    obtain ⟨_, e3, hD⟩ := (fun hx => peel_call (args_one (t := .obj) (o := .reg (aR b nj)) hx) hD) c2
    flat at hD
    replace hD := (fun hy => peel_jmp (k := nj) (x := V nj 4) (o := .reg (varReg (V nj 8) (nt + 3))) (old := jps) rfl rfl
      (fun I hI => (hj I hI).1) rfl rfl rfl hy hD) lk_eq
    flat at hD
    subst hD
    obtain ⟨s3, B', h1, h9⟩ := (fun a b c d e => drain_one (k := nj) (x := V nj 4) (old := jps) a hj b c d e rfl h2) rfl rfl rfl rfl rfl
    flat at h1
    subst hb
    obtain ⟨_, e4, h1⟩ := (fun hx => peel_dec (r := cR b nj) hx h1) ((lk_ne (V_ne (by decide) (by decide) (by decide))).trans c1)
    flat at h1
    obtain ⟨_, e5, h1⟩ := (fun hx => peel_dec (r := aR b nj) hx h1) ((lk_ne (V_ne (by decide) (by decide) (by decide))).trans c2)
    flat at h1
    have low4 : ∀ {z : Nat}, z < 256 * (nj + 1) → z ≠ V nj 4 := fun {z} hz => by
      have : z ≠ 256 * (nj + 1) + 4 := Nat.ne_of_lt (Nat.lt_of_lt_of_le hz (Nat.le_add_right _ _))
      exact this
    have carry : ∀ {z : Nat} {oz : Operand}, z < 256 * (nj + 1) → lk vt vo z = some (i64, oz) → OpOldJ nt nj oz →
        lk ((V nj 4, i64) :: vt) ((V nj 4, .reg (jpPhiReg nj (V nj 4))) :: vo) z = some (i64, oz) ∧ OpOldJ (nt + 4) (nj + 1) oz :=
      fun hz l old => ⟨(lk_ne (low4 hz)).trans l, old.mono (Nat.le_add_right _ _) (Nat.le_succ _)⟩
    have c0 := carry (by omega) h0.look h0.old
    have c1' := carry (by omega) h1'.look h1'.old
    have cx := carry hlt hx.look hx.old
    obtain ⟨_, L, st1, y, h1, T, O, y1, y2, ly, below, above, ok⟩ := (fun a b c d => peel_join (nO := nO) (wO := wO) (o := o) q1 q2 a b c hlt d rfl h1)
      ⟨c0.1, c0.2⟩ ⟨c1'.1, c1'.2⟩ ⟨cx.1, cx.2⟩ ⟨lk_eq, .inl ⟨_, rfl, .inr ⟨nj, _, Nat.lt_succ_self _, rfl⟩⟩⟩
    replace below : ∀ z : Nat, z < 256 * (nj + 1) → st1.lookupVar? z = lk vt vo z := fun z hz =>
      (below z (Nat.lt_of_lt_of_le hz (Nat.le_add_right _ 9))).trans (lk_ne (low4 hz))
    have o0 : ∀ {z : Nat} {oz : Operand}, z < 256 * (nj + 1) → lk vt vo z = some (i64, oz) → OpOldJ (nt + 4) (nj + 1) oz → Look st1 i64 z oz :=
      fun hz l old => ⟨(below _ hz).trans l, old.mono (by rw [← T]; exact ok.le) (by rw [O.uid]; exact Nat.le_refl _)⟩
    obtain ⟨Ls, E, len, K, bk, l, j, J⟩ := ih (nj + 1) L.t (st := st1) (o := L.o) (fun j j1 j2 => hq j (by omega) (by omega)) (by
        refine ⟨O.uid, T.symm, O.blk, O.arm, O.watch, O.fast, ?_⟩
        rw [O.jps]
        intro I hI
        rcases List.mem_append.mp hI with hI | hI
        · exact ⟨Nat.lt_succ_of_lt (hj I hI).1, (hj I hI).2⟩
        · obtain rfl := List.mem_singleton.mp hI
          exact ⟨Nat.lt_succ_self _, rfl⟩)
      (by
        intro j j1 j2
        obtain ⟨c1, c2, c3⟩ := hc j (by omega) (by omega)
        have up : ∀ a, 256 * (nj + 2) ≤ V j a := fun a => by
          show 256 * (nj + 2) ≤ 256 * (j + 1) + a
          omega
        have go : ∀ {a : Nat} {z}, a < 10 → lk vt vo (V j a) = z → st1.lookupVar? (V j a) = z := fun ha h =>
          (above _ (up _)).trans ((lk_ne (V_ne' (by omega) ha (by decide))).trans h)
        exact ⟨go (by decide) c1, go (by decide) c2, go (by decide) c3⟩)
      (o0 (by omega) h0.look c0.2) (o0 (by omega) h1'.look c1'.2) ly (by omega) (by omega) h1 h9
    rw [O.jps, ← List.append_cons] at j
    refine ⟨L :: Ls, E, by simp [len], ⟨ok, K⟩, ?_, _ :: l, j, _, l, rfl, ⟨rfl, rfl, rfl, rfl⟩, J⟩
    rw [bk, O.blocks]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl

end ThreadRules.LL
