import LeanNative.Proofs.Passes.ModRefines

namespace LeanNative.Proofs.Passes.NatCountdownSpecProofs
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Transform.NatCountdownSpec LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some i64_clamp obsClosed_word)

abbrev Post := Val → Heap → Prop
def word (n : Nat) := Val.word .i64 (BitVec.ofNat 64 n)
def small : Val → Bool
  | .imm n => decide (n < 2^63)
  | _ => false

/-- Only representable tags enter the fast path. The semantics also allows
    abstract non-runtime values; the guard sends those to the original code. -/
structure NatShimSpec (ext : ExtOracle) : Prop where
  test : ∀ v h Q, ext "lean_native_rt_is_scalar" [v] h Q ↔
    Q (.word .i8 (if small v then 1 else 0)) h
  unbox : ∀ n, n < 2^63 → ∀ h Q, ext "lean_native_rt_unbox" [.imm n] h Q ↔ Q (word n) h
  eq : ∀ n m, n < 2^63 → m < 2^63 → ∀ h Q, ext "lean_native_rt_nat_dec_eq" [.imm n,.imm m] h Q ↔
    Q (.word .i8 (if n = m then 1 else 0)) h
  sub : ∀ n m, n < 2^63 → m < 2^63 → ∀ h Q,
    ext "lean_native_rt_nat_sub" [.imm n,.imm m] h Q ↔ Q (.imm (n-m)) h
  cast : ∀ n, n < 2^63 → ∀ h Q, ext "lean_native_rt_uint64_of_nat" [.imm n] h Q ↔ Q (word n) h

def admitted : DeclAdmitted := fun _ ps _ e _ =>
  ∀ n a, ps = params n a → e.lookup? 1 ≠ none

variable {p t : ProgEnv} {e o cap : VarEnv} {h : Heap} {Q R : Post} {k j : Code}
  {fn : String} {m : Module} {ext : ExtOracle} {n : Nat}

private theorem extracted {c : Code} (h : extract c = some k) : c = source k := by
  unfold extract at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := ok
  cases h; rfl

private theorem external {f : String} {x : VarId} {ty : LNIRType} {xs : List VarId}
    {vs : List Val} {v : Val} (he : OmniEval p e [] h (.call x ty f xs k) Q)
    (hf : p.decls.find? (·.name == f) = none) (ha : xs.mapM e.lookup? = some vs)
    (hx : ∀ q, p.extCall f vs h q ↔ q v h) : OmniEval p (e.bind x v) [] h k Q := by
  cases he with
  | callInternal _ hd => rw [hf] at hd; contradiction
  | callExtern hm _ ho hk => rw [ha] at hm; cases hm; exact hk _ _ ((hx _).mp ho)

def frame (cap : VarEnv) (n : Nat) (v : Val) := (cap.bind 0 (word n)).bind 1 v
def stack (cap : VarEnv) (j : Code) : JPEnv := [.mk 0 words cap [] (loop j)]
def agrees (e o : VarEnv) := ∀ x, scalarVar x = true → ∀ v, e.lookup? x = some v → o.lookup? x = some v

private theorem agrees.bind (a : agrees e o) (x : VarId) (v : Val) :
    agrees (e.bind x v) (o.bind x v) := by
  intro y hy w hw
  rw [lookup_bind] at hw ⊢
  split at hw <;> simp_all only [↓reduceIte]
  exact a y hy w hw

private theorem args {xs : List VarId} {vs : List Val} (a : agrees e o)
    (ok : xs.all scalarVar = true) (ha : xs.mapM e.lookup? = some vs) : xs.mapM o.lookup? = some vs := by
  induction xs generalizing vs with
  | nil => exact ha
  | cons x xs ih =>
    obtain ⟨v,ws,hx,hs,rfl⟩ := mapM_cons_some ha
    simp only [List.all_cons, Bool.and_eq_true] at ok
    simp [List.mapM_cons, a x ok.1 _ hx, ih ok.2 hs]

private theorem tailSim {body : Code} {d : Decl} {a b : String}
    (hd : p.decls.find? (·.name == fn) = some d) (hp : d.params = params a b)
    (ih : ∀ v q, OmniEval p [(1,v),(0,.imm n)] [] h d.body q →
      (∀ w h', q w h' → R w h') → OmniEval t (frame cap n v) (stack cap body) h (loop body) R)
    (ok : jump? fn k = some j) (he : OmniEval p e [] h k Q) (ag : agrees e o)
    (hn : e.lookup? 5 = some (.imm n)) (hw : o.lookup? 6 = some (word n))
    (post : ∀ w h', Q w h' → R w h') : OmniEval t o (stack cap body) h j R := by
  generalize ([] : JPEnv) = js at he
  induction he generalizing o j with
  | letLit he rec =>
    unfold jump? at ok
    split at ok <;> try contradiction
    rename_i shape; cases shape
    split at ok <;> try contradiction
    rename_i good
    obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at good
    refine .letLit (rec ih hj (ag.bind _ _) ?_ ?_ post)
    · rw [lookup_bind]
      split <;> first | exact hn | subst_vars; exact absurd good.1 (by decide)
    · rw [lookup_bind]
      split <;> first | exact hw | subst_vars; exact absurd good.1 (by decide)
  | letOp ha hv _ rec =>
    unfold jump? at ok
    split at ok <;> try contradiction
    rename_i shape; cases shape
    split at ok <;> try contradiction
    rename_i good
    obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at good
    refine .letOp (args ag good.2 ha) hv (rec ih hj (ag.bind _ _) ?_ ?_ post)
    · rw [lookup_bind]
      split <;> first | exact hn | subst_vars; exact absurd good.1.1 (by decide)
    · rw [lookup_bind]
      split <;> first | exact hw | subst_vars; exact absurd good.1.1 (by decide)
  | callInternal ha hf hb hc hk =>
    unfold jump? at ok
    split at ok <;> try contradiction
    rename_i shape; cases shape
    split at ok <;> try contradiction
    rename_i good
    simp only [Bool.and_eq_true, beq_iff_eq] at good
    obtain ⟨⟨rfl,rfl⟩,hy⟩ := good
    cases ok
    rw [hd] at hf; cases hf
    obtain ⟨_,_,h5,hs,rfl⟩ := mapM_cons_some ha
    obtain ⟨v,_,hv,ht,rfl⟩ := mapM_cons_some hs
    rw [hn] at h5; cases h5; cases ht
    rw [hp] at hb; cases hb
    refine .jmp (argVals := [word n,v]) (params := words) (capEnv := cap) (capJps := [])
      (body := loop body) (by simp [List.mapM_cons, hw, ag _ hy _ hv]) rfl rfl (ih v _ hc ?_)
    intro w h' q
    cases hk w h' q with
    | ret hx _ hr => simp [lookup_bind] at hx; subst_vars; exact post _ _ hr
  | callExtern _ hf =>
    unfold jump? at ok
    split at ok <;> try contradiction
    rename_i shape; cases shape
    split at ok <;> try contradiction
    rename_i good
    simp only [Bool.and_eq_true, beq_iff_eq] at good
    rw [good.1.1, hd] at hf; contradiction
  | _ => simp [jump?] at ok

private theorem predWord (n : Nat) (h : Heap) :
    evalPrimOp (.sub .i64) [word (n+1), evalLit (.word .i64 1)] h = some (word n) := by
  have add : BitVec.ofNat 64 (n+1) = BitVec.ofNat 64 n + 1 := by rw [BitVec.ofNat_add]; rfl
  simp [evalPrimOp, word, evalLit, i64_clamp, add, BitVec.add_sub_cancel]
  rfl

private theorem nonzero (bound : n + 1 < 2^63) :
    (evalLit (Lit.word .i64 0).normalized == word (n+1)) = false := by
  change (Val.word .i64 0 == Val.word .i64 (BitVec.ofNat 64 (n+1))) = false
  change (true && (0#64 == BitVec.ofNat 64 (n+1))) = false
  simp only [Bool.true_and, beq_eq_false_iff_ne]
  intro eq
  have := congrArg BitVec.toNat eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n+1 < 2^64)] at this
  simp at this

private theorem fast {d : Decl} {a b : String} {v : Val}
    (spec : NatShimSpec ext) (cl : clear m)
    (hd : m.decls.find? (·.name == fn) = some d) (hp : d.params = params a b)
    (src : d.body = source k) (ok : jump? fn k = some j)
    (bound : n < 2^63) (hn : e.lookup? 0 = some (.imm n)) (hv : e.lookup? 1 = some v)
    (keep : ∀ x, 6 < x → ∀ w, e.lookup? x = some w → cap.lookup? x = some w)
    (he : OmniEval (progOf ext m) e [] h (source k) Q) (post : ∀ w h', Q w h' → R w h') :
    OmniEval t (frame cap n v) (stack cap j) h (loop j) R := by
  induction n generalizing e v Q with
  | zero =>
    cases he with
    | letLit hc =>
      have hb := external hc (cl _ (by simp))
        (by simp [List.mapM_cons, lookup_bind, hn, evalLit]) (spec.eq 0 0 bound bound h)
      cases hb with
      | cases hx hm hb =>
        simp [lookup_bind] at hx
        subst_vars
        change some (_, Code.rcDec 0 1 (.ret 1)) = _ at hm
        cases hm
        cases hb with
        | rcDec hx hh hr =>
          simp [lookup_bind, hn] at hx; subst_vars
          simp only [heapRcDec, heapRcDecAux, Option.some.injEq] at hh; subst_vars
          cases hr with
          | ret hx hw hq =>
            simp [lookup_bind, hv] at hx; subst_vars
            exact .cases (scrutVal := word 0) (by simp [frame,lookup_bind]) rfl
              (.ret (by simp [frame,lookup_bind]) hw (post _ _ hq))
  | succ n ih =>
    cases he with
    | letLit hc =>
      have hb := external hc (cl _ (by simp))
        (by simp [List.mapM_cons, lookup_bind, hn, evalLit]) (spec.eq (n+1) 0 bound (by decide) h)
      cases hb with
      | cases hx hm hb =>
        simp [lookup_bind] at hx; subst_vars
        change some (_, Code.letLit 4 .obj (.imm 1) (.call 5 .obj "lean_native_rt_nat_sub" [0,4]
          (.rcDec 0 1 (.call 6 (.scalar .i64) "lean_native_rt_uint64_of_nat" [5] k)))) = _ at hm
        cases hm
        cases hb with
        | letLit hs =>
          have hr := external hs (cl _ (by simp))
            (by simp [List.mapM_cons, lookup_bind, hn, evalLit]) (spec.sub (n+1) 1 bound (by decide) h)
          cases hr with
          | rcDec hx hh hu =>
            simp [lookup_bind, hn] at hx; subst_vars
            simp only [heapRcDec, heapRcDecAux, Option.some.injEq] at hh; cases hh
            have hk := external hu (cl _ (by simp))
              (by simp [List.mapM_cons,lookup_bind]) (spec.cast n (by omega) h)
            refine .cases (scrutVal := word (n+1)) (by simp [frame,lookup_bind])
              (by rw [matchCases, nonzero bound]; rfl) (.letLit (.letOp
                (by simp [List.mapM_cons,frame,lookup_bind]) (predWord n h) ?_))
            refine tailSim (n := n) (d := d) (p := progOf ext m) (fn := fn) hd hp ?_ ok hk ?_
              (by simp [lookup_bind]) (by simp [lookup_bind]) post
            · intro w q ref imp
              rw [src] at ref
              refine ih (by omega) rfl rfl ?_ ref imp
              intro x gt z hz
              change 6 < (x : Nat) at gt
              have e1 : (1 == x) = false := beq_eq_false_iff_ne.mpr (fun eq => by subst x; exact absurd gt (by decide))
              have e0 : (0 == x) = false := beq_eq_false_iff_ne.mpr (fun eq => by subst x; exact absurd gt (by decide))
              simp [VarEnv.lookup?,e1,e0] at hz
            · intro x good w hw
              simp [scalarVar] at good
              rcases good with rfl | ge
              · simpa [lookup_bind,frame,hv] using hw
              · by_cases eq : x = 6
                · simpa [lookup_bind,eq] using hw
                · change 6 ≤ (x : Nat) at ge
                  change (x : Nat) ≠ 6 at eq
                  have h0 : x ≠ 0 := fun h => by subst x; exact absurd ge (by decide)
                  have h1 : x ≠ 1 := fun h => by subst x; exact absurd ge (by decide)
                  have h2 : x ≠ 2 := fun h => by subst x; exact absurd ge (by decide)
                  have h3 : x ≠ 3 := fun h => by subst x; exact absurd ge (by decide)
                  have h4 : x ≠ 4 := fun h => by subst x; exact absurd ge (by decide)
                  have h5 : x ≠ 5 := fun h => by subst x; exact absurd ge (by decide)
                  simp [lookup_bind,eq,h2,h3,h4,h5] at hw
                  simp [frame,lookup_bind,eq,h0,h1,h4]
                  exact keep x (Nat.lt_of_le_of_ne ge (Ne.symm eq)) w hw

private theorem findDecl (m : Module) (f : String) :
    (mapped m).decls.find? (·.name == f) = (m.decls.find? (·.name == f)).map runDecl := by
  unfold mapped
  rw [List.find?_map]; rfl

private theorem invoke {x : VarId} {s : ScalarTy} {f : String} {v r : Val}
    (hf : m.decls.find? (·.name == f) = none) (hv : e.lookup? 0 = some v)
    (spec : ∀ q, ext f [v] h q ↔ q r h)
    (hk : OmniEval (progOf ext (mapped m)) (e.bind x r) [] h k Q) :
    OmniEval (progOf ext (mapped m)) e [] h (.call x (.scalar s) f [0] k) Q := by
  refine .callExtern (argVals := [v]) (Qmid := fun w h' => w = r ∧ h' = h)
    (by simp [List.mapM_cons,hv]) ((findDecl m f).trans (by rw [hf]; rfl))
    ((spec _).mpr ⟨rfl,rfl⟩) ?_
  rintro _ _ ⟨rfl,rfl⟩; exact hk

private theorem entry {d : Decl} (spec : NatShimSpec ext) (cl : clear m)
    (hd : m.decls.find? (·.name == fn) = some d) (ad : ∀ a b, d.params = params a b → e.lookup? 1 ≠ none)
    (he : OmniEval (progOf ext m) e [] h d.body Q)
    (same : OmniEval (progOf ext (mapped m)) e [] h d.body Q) :
    OmniEval (progOf ext (mapped m)) e [] h (runDecl d).body Q := by
  simp only [runDecl,candidate]
  split <;> try exact same
  rename_i j ok
  split at ok <;> try contradiction
  rename_i a b body hp _ _ hx
  have src := extracted hx
  have name := (List.find?_some hd)
  simp only [beq_iff_eq] at name
  subst fn
  obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp (ad a b hp)
  rw [src] at same he ⊢
  have h0 : e.lookup? 0 ≠ none := by
    intro bad
    cases he with
    | letLit hc =>
      cases hc with
      | callInternal ha | callExtern ha => simp [List.mapM_cons,lookup_bind,bad] at ha
  obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp h0
  refine invoke (cl _ (by simp)) hu (spec.test u h) ?_
  cases hs : small u with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine .cases (scrutVal := .word .i8 0) (by simp [lookup_bind]) rfl ?_
    cases same with
    | letLit hk =>
      apply OmniEval.letLit
      simpa only [VarEnv.bind, List.filter_cons, show (2 != (2 : VarId)) = false from rfl,
        Bool.false_eq_true, ↓reduceIte,List.filter_filter, Bool.and_self] using hk
  | true =>
    cases u <;> simp only [small, decide_eq_true_eq] at hs <;> try contradiction
    rename_i n
    simp only [↓reduceIte]
    refine .cases (scrutVal := .word .i8 1) (by simp [lookup_bind]) rfl ?_
    refine invoke (cl _ (by simp)) (by simp [lookup_bind,hu]) (spec.unbox n hs h) ?_
    refine .jp (.jmp (params := words) (capJps := []) (body := loop j) (argVals := [word n,v])
      (by simp [List.mapM_cons,lookup_bind,hv]) rfl rfl ?_)
    refine fast (d := d) (fn := d.name) (cap := (e.bind 2 (.word .i8 1)).bind 3 (word n))
      spec cl hd hp src ok hs hu hv ?_ he (fun _ _ q => q)
    intro x gt w hw
    have h2 : x ≠ 2 := fun h => by subst x; exact absurd gt (by decide)
    have h3 : x ≠ 3 := fun h => by subst x; exact absurd gt (by decide)
    simp [lookup_bind,h2,h3,hw]

private theorem sim {js : JPEnv} (spec : NatShimSpec ext) (cl : clear m)
    (he : OmniEval (progOf ext m) e js h k Q) : OmniEval (progOf ext (mapped m)) e js h k Q := by
  induction he with
  | ret a b c => exact .ret a b c
  | letLit _ i => exact .letLit i
  | letOp a b _ i => exact .letOp a b i
  | alloc a b c _ i => exact .alloc a b c i
  | reuse a b c d _ i => exact .reuse a b c d i
  | rcInc a b _ i => exact .rcInc a b i
  | rcDec a b _ i => exact .rcDec a b i
  | @callInternal env js heap dst ty fn xs vs d ce k q r ha hd hp hc _ ib ik =>
    refine .callInternal (d := runDecl _) ha ((findDecl m _).trans
      (congrArg (Option.map runDecl) hd)) hp (entry spec cl hd ?_ hc ib) ik
    intro a b eq
    rw [eq] at hp
    cases vs with
    | nil => cases hp
    | cons v vs =>
      cases vs with
      | nil => cases hp
      | cons w vs => cases vs <;> cases hp; simp [lookup_bind]
  | callExtern ha hd hx _ ik => exact .callExtern ha ((findDecl m _).trans
      (congrArg (Option.map runDecl) hd)) hx ik
  | cases a b _ i => exact .cases a b i
  | jp _ i => exact .jp i
  | jmp a b c _ i => exact .jmp a b c i
  | guardTrue a _ i => exact .guardTrue a i
  | guardFalse a _ i => exact .guardFalse a i

theorem natCountdownSpec_passSound (spec : NatShimSpec ext) :
    PassSound ext admitted (fun _ => True) runModule := by
  intro m _
  refine ⟨trivial, ?_⟩
  unfold runModule
  split
  case isFalse => exact ModRefines.refl _ _ _
  rename_i on
  have cl := of_decide_eq_true (Bool.and_eq_true_iff.mp on).2
  intro fn d hd
  refine ⟨runDecl d, by rw [findDecl,hd]; rfl, rfl, ?_⟩
  intro roots e h Q ad _ he
  exact entry spec cl hd ad he (sim spec cl he)

/- A total model of the five required equations. The pointer case is an
   abstract boxed zero. Unboxing a pointer has no derivation. -/
def model : ExtOracle
  | "lean_native_rt_is_scalar", [v], h, q => q (.word .i8 (if small v then 1 else 0)) h
  | "lean_native_rt_unbox", [.imm n], h, q => q (word n) h
  | "lean_native_rt_nat_dec_eq", [.imm n,.imm b], h, q => q (.word .i8 (if n = b then 1 else 0)) h
  | "lean_native_rt_nat_dec_eq", [.ptr 0,.imm 0], h, q => q (.word .i8 1) h
  | "lean_native_rt_nat_sub", [.imm n,.imm b], h, q => q (.imm (n-b)) h
  | "lean_native_rt_uint64_of_nat", [.imm n], h, q => q (word n) h
  | _, _, _, _ => False

theorem model_spec : NatShimSpec model := by
  constructor <;> intros <;> rfl

def exampleTail : Code := .call 7 (.scalar .i64) "count" [5,6] (.ret 7)
def sample (c : Code) : Decl :=
  { name := "count", params := params "n" "a", retTy := .scalar .i64, recursive := true, body := c }
def singleton (c : Code) : Module := { moduleName := "test", decls := [sample c] }
def ref := singleton (source exampleTail)
def inner : Code := .jmp 0 [6,6]
def unguarded : Code := .call 3 (.scalar .i64) "lean_native_rt_unbox" [0]
  (.jp 0 words (loop inner) (.jmp 0 [3,1]))

theorem countdown_fires : runModule ref = singleton (guarded (source exampleTail) inner) := rfl

private theorem base {u : Val} {h' : Heap} {v : Val}
    (eq : ∀ q, model "lean_native_rt_nat_dec_eq" [u,.imm 0] h q ↔ q (.word .i8 1) h)
    (dec : heapRcDec h u 1 = some h') (wf : valWellFormed h' v = true) (q : Q v h') :
    OmniEval (progOf model ref) [(1,v),(0,u)] [] h (source exampleTail) Q := by
  refine .letLit (.callExtern (argVals := [u,.imm 0]) (Qmid := fun w s => w = .word .i8 1 ∧ s = h)
    rfl rfl ((eq _).mpr ⟨rfl,rfl⟩) ?_)
  rintro _ _ ⟨rfl,rfl⟩
  exact .cases rfl rfl (.rcDec rfl dec (.ret rfl wf q))

theorem countdown_positive :
    OmniEval (progOf model (runModule ref)) [(1,word 9),(0,.imm 1)] [] {}
      (guarded (source exampleTail) inner) (fun v _ => v = word 0) := by
  have he : OmniEval (progOf model ref) [(1,word 9),(0,.imm 1)] [] {}
      (source exampleTail) (fun v _ => v = word 0) := by
    refine .letLit (.callExtern (Qmid := fun w s => w = .word .i8 0 ∧ s = {}) rfl rfl ?_ ?_)
    · exact ⟨rfl,rfl⟩
    rintro _ _ ⟨rfl,rfl⟩
    refine .cases rfl rfl (.letLit (.callExtern (Qmid := fun w s => w = .imm 0 ∧ s = {}) rfl rfl ?_ ?_))
    · exact ⟨rfl,rfl⟩
    rintro _ _ ⟨rfl,rfl⟩
    refine .rcDec (h' := {}) rfl (by simp [heapRcDec,heapRcDecAux]) (.callExtern
      (Qmid := fun w s => w = word 0 ∧ s = {}) rfl rfl ?_ ?_)
    · exact ⟨rfl,rfl⟩
    rintro _ _ ⟨rfl,rfl⟩
    refine .callInternal (d := sample (source exampleTail)) (Qmid := fun w _ => w = word 0)
      rfl rfl rfl (base (u := .imm 0) (v := word 0) (h' := {}) (fun _ => Iff.rfl)
        (by simp [heapRcDec,heapRcDecAux]) rfl rfl) ?_
    rintro _ _ rfl; exact .ret rfl rfl rfl
  obtain ⟨d,hd,_,hr⟩ := (natCountdownSpec_passSound model_spec ref trivial).2
    "count" (sample (source exampleTail)) rfl
  rw [countdown_fires] at hd
  change some (sample (guarded (source exampleTail) inner)) = some d at hd
  cases hd
  exact hr [] _ _ _ (fun _ _ _ => Option.some_ne_none (word 9)) (obsClosed_word 0) he

theorem unguarded_not_modRefines : ¬ ModRefines model admitted ref (singleton unguarded) := by
  intro r
  obtain ⟨d,hd,_,hr⟩ := r "count" (sample (source exampleTail)) rfl
  change some (sample unguarded) = some d at hd
  cases hd
  let heap : Heap := { nextAddr := 1, cells := [(0,⟨2,0,[],[]⟩)] }
  have he : OmniEval (progOf model ref) [(1,word 9),(0,.ptr 0)] [] heap
      (source exampleTail) (fun v _ => v = word 9) :=
    base (u := .ptr 0) (v := word 9) (fun _ => Iff.rfl) (by rw [heapRcDec,heapRcDecAux] <;> first | rfl | decide) rfl rfl
  have bad := hr [] [(1,word 9),(0,.ptr 0)] heap _ (fun _ _ _ => Option.some_ne_none (word 9))
    (obsClosed_word 9) he
  cases bad with
  | callInternal _ hf => cases hf
  | callExtern ha _ hx =>
    change some [Val.ptr 0] = _ at ha
    cases ha; exact hx

end LeanNative.Proofs.Passes.NatCountdownSpecProofs
