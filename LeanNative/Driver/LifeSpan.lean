import LeanNative.Driver.LifeCells

namespace LeanNative.Life
open Loop KRules

def atW (s : St) (b i : Nat) := word (s.bufs.get b) i
def Has (s : St) (b p n : Nat) (f : Nat → W) := ∀ i, i < n → atW s b (p+i) = f i
structure Span (s t : St) (b p n : Nat) (f : Nat → W) : Prop where
  inside : Has t b p n f
  outside : ∀ i, i < p ∨ p+n ≤ i → atW t b i = atW s b i

theorem Span.empty (s : St) (b p : Nat) (f : Nat → W) : Span s s b p 0 f :=
  ⟨fun _ h => False.elim (by omega),fun _ _ => rfl⟩
variable {s t u : St} {b p n m : Nat} {f g : Nat → W}
theorem Span.append (h : Span s t b p n f) (k : Span t u b (p+n) m g)
    (e : ∀ i, i < m → g i = f (n+i)) : Span s u b p (n+m) f := by
  constructor
  · intro i hi; by_cases l : i < n
    · rw [k.outside _ (by omega),h.inside _ l]
    · rw [show p+i = p+n+(i-n) by omega,k.inside _ (by omega),e _ (by omega),Nat.add_sub_of_le (by omega)]
  · intro i hi; rw [k.outside _ (by omega),h.outside _ (by omega)]
theorem Span.copy (h : Span s t b p n f) (e : u.bufs = t.bufs) : Span s u b p n f := by
  constructor
  · intro i hi; unfold atW; rw [e]; exact h.inside _ hi
  · intro i hi; unfold atW; rw [e]; exact h.outside _ hi
theorem Span.congr (h : Span s t b p n f) (e : ∀ i, i < n → f i = g i) : Span s t b p n g :=
  ⟨fun i hi => (h.inside i hi).trans (e i hi),h.outside⟩
theorem Span.keep {q l : Nat} (h : Span s t b p n f) (a : Has s b q l g)
    (e : q+l ≤ p ∨ p+n ≤ q) : Has t b q l g := by
  intro i hi; rw [h.outside _ (by omega),a i hi]

theorem span_one (s : St) (b p : Nat) (x : W) (h : p+1 ≤ (s.bufs.get b).size/8) :
    Span s (s.put .i64 b p x) b p 1 (fun _ => x) := by
  have eq (j : Nat) : atW (s.put .i64 b p x) b j = if j=p then x else atW s b j :=
    put_rd (w := .i64) (by decide) x j (by change p*8+8 ≤ (s.bufs.get b).size;omega)
  constructor
  · intro i hi; rw [eq,ite_eq_left (by omega)]
  · intro i hi; rw [eq,ite_eq_right (by omega)]

theorem span_eight (s : St) (b p : Nat) (v : Vector W 8) (h : p+8 ≤ (s.bufs.get b).size/8)
    (f : Nat → W) (e : ∀ i (hi : i < 8), v[i] = f i) : Span s (storeV s b p v) b p 8 f := by
  constructor
  · intro i hi; unfold atW; rw [storeV_get _ _ _ _ h,rd_wr_in _ _ _ h i hi,e]
  · intro i hi; unfold atW; rw [storeV_get _ _ _ _ h,rd_wr _ _ _ (by simpa using h),ite_eq_right (by simp;omega)]

def Val (s : St) (j x : Nat) := EvN s.vars (q j) x
theorem Val.stable {j x : Nat} (h : Val s j x) (e : Stable s t) (hj : j < 8) : Val t j x :=
  (congrArg BitVec.toNat (e j hj)).trans h
theorem Val.set {i j x : Nat} (h : Val s j x) (v : W) (e : j ≠ i) : Val (setR s i v) j x :=
  (congrArg BitVec.toNat ((reg_write s i v j).trans (ite_eq_right e))).trans h

theorem iterate {inp : Nat → ByteArray} {j : Nat} {lo hi st : Q} {body : Stmt} {a z d : Nat}
    (P : Nat → St → Prop) (hl : EvN s.vars lo a) (hh : EvN s.vars hi z) (hd : EvN s.vars st d)
    (hp : 0 < d) (hw : z+d ≤ 2^64) (ok : s.ok = true)
    (set : ∀ k t v, P k t → P k (setR t j v)) (init : P 0 s)
    (step : ∀ k t, a+k*d < z → P k t → t.ok = true → (∀ b, (t.bufs.get b).size = (s.bufs.get b).size) →
      Val t j (a+k*d) → (body.exec inp t).ok = true ∧ P (k+1) (body.exec inp t)) :
    let t := (Stmt.for_ j lo hi st body).exec inp s
    t.ok = true ∧ P (trip a z d) t :=
  for_rule P hl hh hd hp hw ok set init (fun k t h ht o r v => step k t h ht o r.size v)

#print axioms Span.append
#print axioms span_eight
#print axioms iterate
end LeanNative.Life
