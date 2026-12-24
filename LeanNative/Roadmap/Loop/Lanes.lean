import LeanNative.Roadmap.Loop.Reason

/-! # Sixteen lanes of 32 bits: values lane by lane, shuffle lists, bytes of a vector store -/

namespace LeanNative.Loop.Lanes

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

abbrev L16 := VExp 16 .i32
abbrev V16 (x : Nat) : Var := (.vec 16 .i32, x)

def at16 (v : Vector (BitVec 32) 16) (l : Nat) : BitVec 32 := v.toArray.getD l 0

/-- Lane `l` of the vector variable `x`. -/
def lv (s : St) (x l : Nat) : BitVec 32 := at16 (s.vars.get (V16 x)) l

/-- Lane `l` of an expression. -/
def le (env : Env) (e : L16) (l : Nat) : BitVec 32 := at16 (e.eval env) l

theorem at16_get (v : Vector (BitVec 32) 16) {l : Nat} (h : l < 16) : at16 v l = v[l] := by
  simp [at16, h]

theorem at16_zip (f : BitVec 32 → BitVec 32 → BitVec 32) (a b : Vector (BitVec 32) 16) {l : Nat}
    (h : l < 16) : at16 (Vector.zipWith f a b) l = f (at16 a l) (at16 b l) := by
  rw [at16_get _ h, at16_get _ h, at16_get _ h, Vector.getElem_zipWith]

theorem at16_ofFn (f : Fin 16 → BitVec 32) {l : Nat} (h : l < 16) :
    at16 (Vector.ofFn f) l = f ⟨l, h⟩ := by rw [at16_get _ h, Vector.getElem_ofFn]

theorem at16_rep (v : BitVec 32) {l : Nat} (h : l < 16) : at16 (Vector.replicate 16 v) l = v := by
  rw [at16_get _ h, Vector.getElem_replicate]

theorem at16_append (a b : Vector (BitVec 32) 16) {k : Nat} (h : k < 32) :
    (a ++ b).toArray.getD k 0 = if k < 16 then at16 a k else at16 b (k - 16) := by
  have e : (a ++ b).toArray.getD k 0 = (a ++ b)[k]'h := by simp [h]
  rw [e]
  split
  · rename_i c; rw [at16_get _ c]; exact Vector.getElem_append_left c
  · rename_i c; rw [at16_get _ (by omega)]; exact Vector.getElem_append_right (by omega) (by omega)

variable {env : Env} {l : Nat} {inp : Nat → ByteArray}

theorem le_bin (op : VBin) (a b : L16) (h : l < 16) :
    le env (.bin op a b) l = op.eval (le env a l) (le env b l) :=
  at16_zip op.eval (a.eval env) (b.eval env) h

theorem le_splat (e : Exp .i32) (h : l < 16) : le env (.splat e) l = e.eval env := at16_rep _ h

theorem le_var (s : St) (x l : Nat) : le s.vars (.var x) l = lv s x l := rfl

theorem maskAt_lt (m : List Nat) (l : Nat) : maskAt m 16 l < 32 := Nat.mod_lt _ (by omega)

theorem le_shuffle (m : List Nat) (a b : L16) (h : l < 16) : le env (.shuffle m a b) l =
    if maskAt m 16 l < 16 then le env a (maskAt m 16 l) else le env b (maskAt m 16 l - 16) :=
  (at16_ofFn (fun i => (a.eval env ++ b.eval env).toArray.getD (maskAt m 16 i) 0) h).trans
    (at16_append (a.eval env) (b.eval env) (maskAt_lt m l))

abbrev vs (x : Nat) (e : L16) : Stmt := .vset 16 .i32 x e

theorem lv_same (s : St) (x : Nat) (e : L16) (l : Nat) : lv ((vs x e).exec inp s) x l = le s.vars e l :=
  congrArg (at16 · l) (setVar_same s (V16 x) _)

theorem lv_ne (s : St) {x y : Nat} (e : L16) (l : Nat) (h : y ≠ x) :
    lv ((vs x e).exec inp s) y l = lv s y l :=
  congrArg (at16 · l) (setVar_ne s _ (by simp [h]))

theorem lv_frame (c : Stmt) {x : Nat} (h : V16 x ∉ c.assigned) (s : St) (l : Nat) :
    lv (c.exec inp s) x l = lv s x l := congrArg (at16 · l) (exec_vars inp c h s)

/-! ## Lists of statements -/

/-- The statements of `l` in order, then `skip` (this is `KRules.block`). -/
def seqs (l : List Stmt) : Stmt := l.foldr Stmt.seq .skip

theorem seqs_append (l r : List Stmt) (s : St) :
    (seqs (l ++ r)).exec inp s = (seqs r).exec inp ((seqs l).exec inp s) := by
  induction l generalizing s with
  | nil => rfl
  | cons c l ih => exact ih _

/-- Invariant rule for `n` groups of statements. -/
theorem flat_rule (f : Nat → List Stmt) (P : Nat → St → Prop) {s : St} (h0 : P 0 s) : ∀ n,
    (∀ k t, k < n → P k t → P (k + 1) ((seqs (f k)).exec inp t)) →
      P n ((seqs ((List.range n).flatMap f)).exec inp s)
  | 0, _ => h0
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, seqs_append]
    have e : [n].flatMap f = f n := by simp
    rw [e]
    exact h n _ (by omega) (flat_rule f P h0 n fun k t hk => h k t (by omega))

theorem map_rule (f : Nat → Stmt) (P : Nat → St → Prop) {s : St} (h0 : P 0 s) (n : Nat)
    (h : ∀ k t, k < n → P k t → P (k + 1) ((f k).exec inp t)) :
    P n ((seqs ((List.range n).map f)).exec inp s) := by
  rw [List.map_eq_flatMap]; exact flat_rule _ P h0 n h

/-! ## Shuffle lists -/

/-- `(x, mask, a, b)` : vector `x` := shuffle of vectors `a` and `b`. -/
abbrev Shuf := Nat × List Nat × Nat × Nat

def shuf (c : Shuf) : Stmt := vs c.1 (.shuffle c.2.1 (.var c.2.2.1 : L16) (.var c.2.2.2 : L16))

/-- Where lane `q.2` of variable `q.1` comes from, one shuffle back. -/
def back (c : Shuf) (q : Nat × Nat) : Nat × Nat :=
  if q.1 = c.1 then
    let k := maskAt c.2.1 16 q.2
    if k < 16 then (c.2.2.1, k) else (c.2.2.2, k - 16)
  else q

/-- And before all of them. -/
def trace (l : List Shuf) (q : Nat × Nat) : Nat × Nat := l.foldr back q

theorem trace_lt (l : List Shuf) (q : Nat × Nat) (h : q.2 < 16) : (trace l q).2 < 16 := by
  induction l with
  | nil => exact h
  | cons c l ih =>
    have := maskAt_lt c.2.1 (trace l q).2
    show (back c (trace l q)).2 < 16
    unfold back; split
    · dsimp only; split
      · assumption
      · show _ - 16 < 16; omega
    · exact ih

theorem shuffles_exec (L : List Shuf) (s : St) : ((seqs (L.map shuf)).exec inp s).ok = s.ok ∧
    ∀ x l, l < 16 → lv ((seqs (L.map shuf)).exec inp s) x l =
      lv s (trace L (x, l)).1 (trace L (x, l)).2 := by
  induction L generalizing s with
  | nil => exact ⟨rfl, fun _ _ _ => rfl⟩
  | cons c L ih =>
    obtain ⟨h1, h2⟩ := ih ((shuf c).exec inp s)
    refine ⟨h1.trans rfl, fun x l hl => (h2 x l hl).trans ?_⟩
    have hq := trace_lt L (x, l) hl
    show _ = lv s (back c (trace L (x, l))).1 (back c (trace L (x, l))).2
    generalize trace L (x, l) = q at hq ⊢
    unfold back
    split
    · rename_i e
      rw [e]
      refine (lv_same s c.1 _ q.2).trans ((le_shuffle _ _ _ hq).trans ?_)
      dsimp only; split <;> rfl
    · rename_i e
      exact lv_ne s _ _ e

/-! ## Loads and stores of a vector -/

theorem vload_exec {s : St} {x o : Nat} {src : Src} {off : Exp .i64} (ho : EvN s.vars off o)
    (hs : o + 64 ≤ (src.get inp s).size) :
    (Stmt.vload 16 .i32 x src off).exec inp s = s.setVar (V16 x)
      (Vector.ofFn fun i : Fin 16 => BitVec.ofNat 32 (readLE (src.get inp s) (o + i * 4) 4)) := by
  unfold EvN at ho
  simp only [Stmt.exec, ho]
  rw [need_true _ (by
    rw [Bool.and_eq_true]; exact ⟨decide_eq_true hs, by decide⟩)]
  rfl

theorem vload_lane {s : St} {x o : Nat} {src : Src} {off : Exp .i64} (ho : EvN s.vars off o)
    (hs : o + 64 ≤ (src.get inp s).size) (hl : l < 16) :
    lv ((Stmt.vload 16 .i32 x src off).exec inp s) x l =
      BitVec.ofNat 32 (readLE (src.get inp s) (o + l * 4) 4) := by
  rw [vload_exec ho hs]
  exact (congrArg (at16 · l) (setVar_same s (V16 x) _)).trans
    (at16_ofFn (fun i => BitVec.ofNat 32 (readLE (src.get inp s) (o + i * 4) 4)) hl)

/-- Byte `k` of a stored number. -/
theorem getB_writeLE_in (b : ByteArray) (off n v k : Nat) (hs : off + n ≤ b.size) (hk : k < n) :
    getB (writeLE b off n v) (off + k) = UInt8.ofNat (v / 256 ^ k) := by
  apply UInt8.toNat_inj.mp
  rw [← readLE_digit _ off n k hk, readLE_writeLE _ _ _ _ hs, UInt8.toNat_ofNat']
  have e : 256 ^ n = 256 ^ k * (256 * 256 ^ (n - k - 1)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

theorem size_words (b : ByteArray) (o n : Nat) (l : List Nat) :
    (writeWords b o n l).size = b.size := by
  induction l generalizing b o with
  | nil => rfl
  | cons v l ih => rw [writeWords, ih, size_writeLE]

theorem getB_words_out (b : ByteArray) (o n : Nat) (l : List Nat) (j : Nat)
    (hs : o + l.length * n ≤ b.size) (h : j < o ∨ o + l.length * n ≤ j) :
    getB (writeWords b o n l) j = getB b j := by
  induction l generalizing b o with
  | nil => rfl
  | cons v l ih =>
    rw [List.length_cons, Nat.succ_mul] at hs h
    rw [writeWords, ih _ _ (by rw [size_writeLE]; omega) (by omega),
      getB_writeLE_out _ _ _ _ _ (by omega) (by omega)]

theorem getB_words_in (b : ByteArray) (o n : Nat) (l : List Nat) (t k : Nat)
    (hs : o + l.length * n ≤ b.size) (ht : t < l.length) (hk : k < n) :
    getB (writeWords b o n l) (o + t * n + k) = UInt8.ofNat (l[t] / 256 ^ k) := by
  induction l generalizing b o t with
  | nil => exact absurd ht (Nat.not_lt_zero _)
  | cons v l ih =>
    rw [List.length_cons, Nat.succ_mul] at hs
    rw [writeWords]
    cases t with
    | zero =>
      rw [getB_words_out _ _ _ _ _ (by rw [size_writeLE]; omega) (by omega), Nat.zero_mul,
        Nat.add_zero]
      exact getB_writeLE_in _ _ _ _ _ (by omega) hk
    | succ t =>
      have := ih (writeLE b o n v) (o + n) t (by rw [size_writeLE]; omega)
        (Nat.lt_of_succ_lt_succ ht)
      rw [Nat.succ_mul, show o + (t * n + n) + k = o + n + t * n + k by omega]
      exact this

/-- A vector store: it changes nothing but 64 bytes of buffer `b`. -/
theorem vstore_exec {s : St} {b o : Nat} {off : Exp .i64} {e : L16} (ho : EvN s.vars off o)
    (hs : o + 64 ≤ (s.bufs.get b).size) :
    let t := (Stmt.vstore 16 .i32 b off e).exec inp s
    t.vars = s.vars ∧ t.ok = s.ok ∧ (t.bufs.get b).size = (s.bufs.get b).size ∧
    (∀ j, j < o ∨ o + 64 ≤ j → getB (t.bufs.get b) j = getB (s.bufs.get b) j) ∧
    ∀ l k, l < 16 → k < 4 →
      getB (t.bufs.get b) (o + l * 4 + k) = UInt8.ofNat ((le s.vars e l).toNat / 256 ^ k) := by
  intro t
  let v : List Nat := (e.eval s.vars).toList.map BitVec.toNat
  have hv : v.length = 16 := by simp [v]
  have et : t = { s with bufs := s.bufs.modify b fun a => writeWords a o 4 v } := by
    unfold EvN at ho
    simp only [t, Stmt.exec, ho]
    rw [ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨decide_eq_true hs, by decide⟩)]
    rfl
  have eb : t.bufs.get b = writeWords (s.bufs.get b) o 4 v := by
    rw [et]
    exact (get_modify _ _ _ _ (lt_of_get_size (by omega))).trans (ite_eq_left rfl)
  refine ⟨by rw [et], by rw [et], by rw [eb, size_words], fun j hj => ?_, fun l k hl hk => ?_⟩
  · rw [eb]; exact getB_words_out _ _ _ _ _ (by omega) (by omega)
  · rw [eb, getB_words_in _ _ _ _ _ _ (by omega) (by omega) hk]
    have : v[l]'(by omega) = (le s.vars e l).toNat :=
      (show v[l]'(by omega) = ((e.eval s.vars)[l]).toNat by simp [v]).trans
        (congrArg BitVec.toNat (at16_get (e.eval s.vars) hl).symm)
    rw [this]

end LeanNative.Loop.Lanes
