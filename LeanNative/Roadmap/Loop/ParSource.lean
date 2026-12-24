import LeanNative.Roadmap.Loop.ParReduce

/-! # The source theorem: the parallel meaning is the sequential one -/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR

attribute [local irreducible] readLE writeLE

/-! ## Summaries of ranges -/

/-- `S i j` is the summary of rounds `[i, j)`, for `i ≤ j ≤ n`: that of no round is the unit, one more
round is joined at the right, and two neighbours are joined. This is all that is asked of a join. -/
structure Splits (J : List (BitVec 64) → List (BitVec 64) → List (BitVec 64)) (u : List (BitVec 64))
    (val : Nat → List (BitVec 64)) (n : Nat) (S : Nat → Nat → List (BitVec 64)) : Prop where
  nil : ∀ i, i ≤ n → S i i = u
  one : ∀ i j, i ≤ j → j < n → J (S i j) (val j) = S i (j + 1)
  join : ∀ i j k, i ≤ j → j ≤ k → k ≤ n → J (S i j) (S j k) = S i k

/-- An associative join with its unit, on lists of `r` words. -/
structure Assoc (r : Nat) (J : List (BitVec 64) → List (BitVec 64) → List (BitVec 64))
    (u : List (BitVec 64)) : Prop where
  assoc : ∀ a b c, a.length = r → b.length = r → c.length = r → J (J a b) c = J a (J b c)
  left : ∀ a, a.length = r → J u a = a
  right : ∀ a, a.length = r → J a u = a

/-- An associative join has summaries of all ranges, for all values. -/
theorem Splits.of_assoc {r : Nat} {J : List (BitVec 64) → List (BitVec 64) → List (BitVec 64)}
    {u : List (BitVec 64)} (h : Assoc r J u) (hu : u.length = r)
    (hJ : ∀ a b, (J a b).length = r) (val : Nat → List (BitVec 64)) (hv : ∀ i, (val i).length = r)
    (n : Nat) : Splits J u val n fun i j => ((List.range' i (j - i)).map val).foldl J u := by
  have len : ∀ (l : List Nat) a, a.length = r → ((l.map val).foldl J a).length = r := by
    intro l
    induction l with
    | nil => intro a ha; exact ha
    | cons x l ih => intro a _; exact ih _ (hJ _ _)
  have key : ∀ (l : List Nat) a, a.length = r →
      (l.map val).foldl J a = J a ((l.map val).foldl J u) := by
    intro l
    induction l with
    | nil => intro a ha; exact (h.right a ha).symm
    | cons x l ih =>
      intro a ha
      simp only [List.map_cons, List.foldl_cons]
      rw [ih _ (hJ _ _), ih (J u (val x)) (hJ _ _), h.left _ (hv x),
        h.assoc _ _ _ ha (hv x) (len l u hu)]
  refine ⟨fun i _ => by simp, fun i j hi _ => ?_, fun i j k h1 h2 _ => ?_⟩
  · rw [show j + 1 - i = (j - i) + 1 by omega, List.range'_1_concat, List.map_append, List.foldl_append,
      show i + (j - i) = j by omega]; rfl
  · rw [← key _ _ (len _ u hu), ← List.foldl_append, ← List.map_append]
    congr 2
    have := List.range'_append (s := i) (m := j - i) (n := k - j) (step := 1)
    rw [Nat.one_mul, show i + (j - i) = j by omega, show j - i + (k - j) = k - i by omega] at this
    exact this

theorem Splits.fold {J : List (BitVec 64) → List (BitVec 64) → List (BitVec 64)}
    {u : List (BitVec 64)} {val : Nat → List (BitVec 64)} {n : Nat}
    {S : Nat → Nat → List (BitVec 64)} (h : Splits J u val n S) {a : Nat} :
    ∀ m, a + m ≤ n → ((List.range' a m).map val).foldl J u = S a (a + m) := by
  intro m
  induction m with
  | zero => intro hm; exact (h.nil a hm).symm
  | succ m ih =>
    intro hm
    rw [List.range'_1_concat, List.map_append, List.foldl_append, ih (by omega)]
    exact h.one _ _ (by omega) (by omega)

/-- Folding the summaries of consecutive ranges. -/
theorem Splits.parts {J : List (BitVec 64) → List (BitVec 64) → List (BitVec 64)}
    {u : List (BitVec 64)} {val : Nat → List (BitVec 64)} {n : Nat}
    {S : Nat → Nat → List (BitVec 64)} (h : Splits J u val n S) {c : Nat → Nat} (h0 : c 0 = 0)
    (hc : ∀ k, c k ≤ c (k + 1)) : ∀ W, c W ≤ n →
    ((List.range W).map fun k => S (c k) (c (k + 1))).foldl J u = S 0 (c W) := by
  have mono : ∀ k, 0 ≤ c k := fun k => Nat.zero_le _
  intro W
  induction W with
  | zero => intro _; rw [h0]; exact (h.nil 0 (Nat.zero_le _)).symm
  | succ W ih =>
    intro hW
    have := hc W
    rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega)]
    exact h.join _ _ _ (mono W) this hW

/-! ## The fold of the chunks' summaries -/

theorem loadAll_exec (inp : Nat → ByteArray) {D : List Var} {base : Exp .i64}
    (hD : base.within D = true) : ∀ {r a off : Nat} (s : St), (∀ v ∈ D, Off v a r) →
    (base.eval s.vars).toNat + off + 8 * r ≤ (inp 0).size →
    (base.eval s.vars).toNat + off + 8 * r < 2 ^ 64 →
    let s' := (loadAll a base off r).exec inp s
    s'.bufs = s.bufs ∧ s'.ok = s.ok ∧ (∀ v, Off v a r → s'.vars.get v = s.vars.get v) ∧
    words s'.vars a r = readWords (inp 0) ((base.eval s.vars).toNat + off) r := by
  intro r
  induction r with
  | zero => intro a off s _ _ _; exact ⟨rfl, rfl, fun _ _ => rfl, rfl⟩
  | succ r ih =>
    intro a off s hd h1 h2
    have eo : ((Exp.bin .add base (lit64 off)).eval s.vars).toNat = (base.eval s.vars).toNat + off := by
      have : ((Exp.bin .add base (lit64 off)).eval s.vars).toNat =
        ((base.eval s.vars).toNat + off % 2 ^ 64) % 2 ^ 64 := BitVec.toNat_add _ _
      rw [this, Nat.add_mod_mod]; exact Nat.mod_eq_of_lt (by omega)
    have e8 : IntWidth.i64.byteSize = 8 := rfl
    simp only [loadAll, Stmt.exec, eo, e8, Src.get]
    rw [decide_eq_true (by omega), par_need_true]
    generalize hv : (BitVec.ofNat IntWidth.i64.bits
      (readLE (inp 0) ((base.eval s.vars).toNat + off) 8)) = v
    have eb : base.eval (s.setVar (.i64, a) v).vars = base.eval s.vars :=
      base.within_eval (fun w hw => Env.get_set_ne _ _ (hd w hw a (Nat.le_refl _) (by omega))) hD
    obtain ⟨i1, i2, i3, i4⟩ := ih (a := a + 1) (off := off + 8) (s.setVar (.i64, a) v)
      (fun w hw k h1 h2 => hd w hw k (by omega) (by omega)) (by rw [eb]; omega) (by rw [eb]; omega)
    refine ⟨i1, i2, fun w hw => ?_, ?_⟩
    · exact (i3 w fun k h1 h2 => hw k (by omega) (by omega)).trans
        (Env.get_set_ne _ _ (hw a (Nat.le_refl _) (by omega)))
    · rw [words_succ, i4, eb, readWords, ← Nat.add_assoc]
      congr 1
      refine (i3 _ fun k h1 _ e => ?_).trans ((Env.get_set_same s.vars (.i64, a) v).trans hv.symm)
      have := congrArg Prod.snd e; simp only [] at this; omega

namespace Par

variable {P : Par}

theorem combine_fold {u : List (BitVec 64)} {one join : List (Exp .i64)}
    (hk : P.kind = .reduce u one join) (hI : P.indep = true) {W : Nat}
    (hW : W * (8 * P.width) < 2 ^ 63) {B : ByteArray} (hB : B.size = W * (8 * P.width))
    {S : Nat → List (BitVec 64)} (hS : ∀ k, k < W → readWords B (k * (8 * P.width)) P.width = S k) :
    (P.combine W).denote [.bytes B] = .buf (enc (((List.range W).map S).foldl (P.joinW join) u)) ∧
    (P.combine W).inBounds [.bytes B] = true := by
  obtain ⟨D, hR⟩ := indep_reduce hk hI
  have hw := hR.small
  have hW' : W ≤ W * (8 * P.width) := Nat.le_mul_of_pos_right _ (by have := hR.pos; omega)
  have hsq : P.combine W = ⟨P.name ++ "__combine", [.bytes],
      P.redS u (.seq (loadAll (P.acc + P.width) (.bin .mul (.var P.idx) (lit64 (8 * P.width))) 0 P.width)
        (P.joinS join)) (lit64 0) (lit64 W), .into (lit64 (8 * P.width))⟩ := by
    simp only [combine, hk]
  generalize hV : (Env.set [] (.i64, 0) (BitVec.ofNat 64 B.size) : Env) = V
  have hst : (P.combine W).start [.bytes B] = St.lend ⟨V, #[], true, 0⟩ 0 (8 * P.width) := by
    rw [hsq]; simp only [K.start]; rw [size8 hw, ← hV]; rfl
  have R := redS_run (P := P) (inputBuf [.bytes B]) (u := u)
    (round := .seq (loadAll (P.acc + P.width) (.bin .mul (.var P.idx) (lit64 (8 * P.width))) 0 P.width)
        (P.joinS join)) (l := 0) (h := W)
    (F := fun i => ((List.range i).map S).foldl (P.joinW join) u) (O := fun _ => True) (fun _ => True)
    hR.lunit hw (by omega) (Nat.zero_le _) rfl trivial (lo := lit64 0) (hi := lit64 W)
    (t := St.lend ⟨V, #[], true, 0⟩ 0 (8 * P.width)) rfl
    (by rw [lit64_eval]; exact Nat.mod_eq_of_lt (by omega)) rfl rfl (Bufs.get_put_same _ _ _)
    (by simp only [St.lend, Bool.true_and]; exact decide_eq_true (by omega)) (fun _ _ => trivial)
    (fun i s _ hi _ h3 h4 h5 => by
      intro s'
      have hiW : i * (8 * P.width) + 8 * P.width ≤ W * (8 * P.width) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
      have eb : ((Exp.bin .mul (.var P.idx) (lit64 (8 * P.width))).eval
          (s.setVar (.i64, P.idx) (BitVec.ofNat 64 i)).vars).toNat = i * (8 * P.width) := by
        have : ((Exp.bin .mul (.var P.idx) (lit64 (8 * P.width))).eval
            (s.setVar (.i64, P.idx) (BitVec.ofNat 64 i)).vars).toNat =
          ((s.setVar (.i64, P.idx) (BitVec.ofNat 64 i)).vars.get (.i64, P.idx)).toNat *
            (8 * P.width % 2 ^ 64) % 2 ^ 64 := BitVec.toNat_mul _ _
        have hi' : ((s.setVar (.i64, P.idx) (BitVec.ofNat 64 i)).vars.get (.i64, P.idx)).toNat =
            i % 2 ^ 64 := congrArg BitVec.toNat (setVar_same s (.i64, P.idx) (BitVec.ofNat 64 i))
        rw [this, hi', Nat.mul_mod_mod]
        rw [Nat.mod_mul_mod]; exact Nat.mod_eq_of_lt (by omega)
      obtain ⟨a1, a2, a3, a4⟩ := loadAll_exec (inputBuf [.bytes B]) (D := [(.i64, P.idx)])
        (base := .bin .mul (.var P.idx) (lit64 (8 * P.width))) (r := P.width) (a := P.acc + P.width)
        (off := 0) (by simp [Exp.within, lit64])
        (s.setVar (.i64, P.idx) (BitVec.ofNat 64 i))
        (fun v hv => by
          rw [List.mem_singleton.mp hv]; exact .of_lt (by simp only [Par.acc, idx]; omega))
        (by rw [eb]; show _ ≤ B.size; omega) (by rw [eb]; omega)
      rw [eb, Nat.add_zero] at a4
      generalize hL : (loadAll (P.acc + P.width) (.bin .mul (.var P.idx) (lit64 (8 * P.width))) 0
        P.width).exec (inputBuf [.bytes B]) (s.setVar (.i64, P.idx) (BitVec.ofNat 64 i)) = L
        at a1 a2 a3 a4
      obtain ⟨c1, c2, _, c4⟩ := joinS_exec (P := P) (inputBuf [.bytes B]) L hR.ljoin hR.hjoin
      have hs' : s' = (P.joinS join).exec (inputBuf [.bytes B]) L := by
        show Stmt.exec _ _ _ = _
        simp only [Stmt.exec, hL]
      rw [hs']
      refine ⟨trivial, ?_, by rw [c1, a1]; exact h4, by rw [c2, a2]; exact h5⟩
      have e1 : words L.vars P.acc P.width = words s.vars P.acc P.width :=
        words_congr fun k h1 h2 => (a3 _ (.of_lt (by simp only []; omega))).trans
          (Env.get_set_ne _ _ fun e => by
            have := congrArg Prod.snd e; simp only [Par.acc, idx] at *; omega)
      have e2 : words L.vars (P.acc + P.width) P.width = S i := a4.trans (hS i hi)
      rw [c4, e1, e2, h3, List.range_succ, List.map_append, List.foldl_append]; rfl)
  have hd : (P.combine W).denote [.bytes B] = .buf (((P.combine W).run [.bytes B]).bufs.get 0) := by
    unfold K.denote; simp only [combine, hk]
  have hbody : (P.combine W).body = P.redS u (.seq (loadAll (P.acc + P.width)
      (.bin .mul (.var P.idx) (lit64 (8 * P.width))) 0 P.width) (P.joinS join)) (lit64 0) (lit64 W) := by
    rw [hsq]
  refine ⟨?_, ?_⟩
  · rw [hd]; unfold K.run; rw [hst, hbody]; exact congrArg _ R.1
  · unfold K.inBounds K.run; rw [hst, hbody]; exact R.2.mpr trivial

theorem length_foldW {u : List (BitVec 64)} {one join : List (Exp .i64)} (hu : u.length = P.width)
    (hj : join.length = P.width) (xs : List Arg) (a b : Nat) :
    (P.foldW u one join xs a b).length = P.width := by
  unfold foldW
  generalize (List.range' a (b - a)).map (P.value one xs) = l
  have : ∀ (l : List (List (BitVec 64))) a, a.length = P.width →
      (l.foldl (P.joinW join) a).length = P.width := by
    intro l
    induction l with
    | nil => intro a ha; exact ha
    | cons x l ih => intro a _; exact ih _ ((List.length_map _).trans hj)
  exact this l u hu

/-- The summaries of the chunks, one after the other in memory. -/
theorem parts_words {u : List (BitVec 64)} {one join : List (Exp .i64)}
    (hk : P.kind = .reduce u one join) (hI : P.indep = true) {xs : List Arg}
    (hx : P.shaped xs = true) {W : Nat} (hW : 0 < W) :
    (joinBytes ((List.range W).map (P.part xs W))).size = W * (8 * P.width) ∧
    ∀ k, k < W → readWords (joinBytes ((List.range W).map (P.part xs W))) (k * (8 * P.width)) P.width =
      P.foldW u one join xs (cut (P.rounds xs) W k) (cut (P.rounds xs) W (k + 1)) := by
  obtain ⟨D, hR⟩ := indep_reduce hk hI
  have hp : ∀ k, k < W → P.part xs W k =
      enc (P.foldW u one join xs (cut (P.rounds xs) W k) (cut (P.rounds xs) W (k + 1))) := by
    intro k h
    unfold part
    rw [(chunk_fold hk hI hx (cut_succ _ _ _) (cut_le (by omega) hW)).res]; rfl
  have hl : ∀ a b, (P.foldW u one join xs a b).length = P.width := length_foldW hR.lunit hR.ljoin xs
  have hs : ∀ k, k < W → (P.part xs W k).size = 8 * P.width := fun k h => by
    rw [hp k h, size_enc, hl]
  -- the buffer itself serves as the whole
  have G := glue_get (part := P.part xs W) (w := 8 * P.width) W hs
  refine ⟨G.1, fun k h => ?_⟩
  have := readWords_enc (P.foldW u one join xs (cut (P.rounds xs) W k) (cut (P.rounds xs) W (k + 1)))
  rw [hl, ← hp k h] at this
  refine Eq.trans (readWords_congr fun e he => ?_) this
  rw [Nat.zero_add]; exact G.2 k h e he

/-- **Source theorem, reductions**: `W` chunks give the sequential result. -/
theorem reduce_par {u : List (BitVec 64)} {one join : List (Exp .i64)}
    (hk : P.kind = .reduce u one join) (hI : P.indep = true) {xs : List Arg}
    (hx : P.shaped xs = true) {S : Nat → Nat → List (BitVec 64)}
    (hS : Splits (P.joinW join) u (P.value one xs) (P.rounds xs) S) {W : Nat} (hW : 0 < W)
    (hW' : W * (8 * P.width) < 2 ^ 63) : P.parDenote W xs = P.seq.denote xs := by
  obtain ⟨h1, h2⟩ := parts_words hk hI hx hW
  have h3 := (combine_fold hk hI hW' h1 h2).1
  have hf : ∀ a b, a ≤ b → b ≤ P.rounds xs → P.foldW u one join xs a b = S a b := by
    intro a b hab hb
    have := hS.fold (a := a) (b - a) (by omega)
    rwa [show a + (b - a) = b by omega] at this
  have h4 : (List.range W).map (fun k => P.foldW u one join xs (cut (P.rounds xs) W k)
      (cut (P.rounds xs) W (k + 1))) =
      (List.range W).map fun k => S (cut (P.rounds xs) W k) (cut (P.rounds xs) W (k + 1)) :=
    List.map_congr_left fun k h => hf _ _ (cut_succ _ _ _) (cut_le (List.mem_range.mp h) hW)
  rw [(seq_fold hk hI hx).res, hf 0 _ (Nat.zero_le _) (Nat.le_refl _)]
  simp only [parDenote, hk] at h3 ⊢
  rw [h3, h4, hS.parts (cut_zero _ _) (cut_succ _ _) W (cut_le (Nat.le_refl _) hW), cut_all hW]

/-- If the sequential run is in contract, so are all chunks and the last fold. -/
theorem reduce_ok {u : List (BitVec 64)} {one join : List (Exp .i64)}
    (hk : P.kind = .reduce u one join) (hI : P.indep = true) {xs : List Arg}
    (hx : P.shaped xs = true) {W : Nat} (hW : 0 < W) (hW' : W * (8 * P.width) < 2 ^ 63)
    (h : P.seq.inBounds xs = true) :
    (∀ k, k < W → P.chunk.inBounds
      (chunkArgs xs (cut (P.rounds xs) W k) (cut (P.rounds xs) W (k + 1))) = true) ∧
    (P.combine W).inBounds [.bytes (joinBytes ((List.range W).map (P.part xs W)))] = true := by
  obtain ⟨h1, h2⟩ := parts_words hk hI hx hW
  refine ⟨fun k h' => ?_, (combine_fold hk hI hW' h1 h2).2⟩
  rw [(chunk_fold hk hI hx (cut_succ _ _ _) (cut_le (by omega) hW)).ok]
  exact fun j _ h3 => (seq_fold hk hI hx).ok.mp h j (Nat.zero_le _)
    (Nat.lt_of_lt_of_le h3 (cut_le (by omega) hW))

end Par

end LeanNative.Loop
