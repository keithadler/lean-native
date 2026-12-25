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

/-- Registers of chunk `j`: the cell, the object with the arguments, the status of the start. -/
def cR (j : Nat) : RegName := varReg (V j 1) (3 + 3 * j)
def aR (j : Nat) : RegName := varReg (V j 2) (3 + 3 * j + 1)
def sR (j : Nat) : RegName := varReg (V j 3) (3 + 3 * j + 2)

/-- Start chunk `j`. -/
def startI (sp : String) (nO wO zO : Operand) (j : Nat) : List LLVMInstr :=
  [allocI (cR j) 16, setI (cR j) 0 zO, setI (cR j) 8 zO,
   allocI (aR j) 24, setI (aR j) 0 nO, setI (aR j) 8 wO, setI (aR j) 16 (.constInt .i64 (BitVec.ofNat 64 j)),
   .call (some (sR j)) (.int .i32) sp [(.ptr 0, .reg (cR j)), (.ptr 0, .reg (aR j))]]

def startC (sp : String) (nO wO zO : Operand) : Nat → Nat → List LLVMInstr
  | 0, _ => []
  | n + 1, i => startI sp nO wO zO i ++ startC sp nO wO zO n (i + 1)

def testB (lbl : BlockLabel) (phis : List PhiNode) (acc : List LLVMInstr) (k t : Nat) : LLVMBlock :=
  { label := lbl, phis, body := acc ++ [.icmp (tmpReg t) .eq (.int .i32) (.reg (sR k)) (.constInt .i32 0)],
    term := .condBr (.reg (tmpReg t)) (blkLabel (2 * k + 2)) (blkLabel (2 * k + 2 + 1)) }
def hitB (jn : String) (k t : Nat) : LLVMBlock :=
  { label := blkLabel (2 * k + 2), phis := [],
    body := [.call (some (varReg (V k 6) (t + 1))) (.int .i32) jn [(.ptr 0, .reg (cR k))], getAt (varReg (V k 7) (t + 2)) (cR k) 8],
    term := .br (jpLabel k) }
def missB (wk : String) (k t : Nat) : LLVMBlock :=
  { label := blkLabel (2 * k + 2 + 1), phis := [],
    body := [.call (some (varReg (V k 8) (t + 3))) (.int .i64) wk [(.ptr 0, .reg (aR k))]], term := .br (jpLabel k) }
def nextI (k t : Nat) (o : Operand) : List LLVMInstr :=
  [decI (cR k), decI (aR k), .add (varReg (V k 9) (t + 4)) .none .i64 o (.reg (jpPhiReg k (V k 4)))]
def phiOf (k t : Nat) : List PhiNode :=
  [{ dst := jpPhiReg k (V k 4), ty := .int .i64,
     incomings := [(.reg (varReg (V k 7) (t + 2)), blkLabel (2 * k + 2)), (.reg (varReg (V k 8) (t + 3)), blkLabel (2 * k + 2 + 1))] }]

/-- The blocks that collect the chunks `k, .., k + n - 1`. -/
def stage (jn wk : String) (ph : Nat → Nat → List PhiNode) :
    Nat → Nat → Nat → BlockLabel → List PhiNode → List LLVMInstr → Operand → List LLVMBlock
  | 0, _, _, lbl, phis, acc, o => [{ label := lbl, phis, body := acc, term := .ret (some (.int .i64, o)) }]
  | n + 1, k, t, lbl, phis, acc, o =>
    testB lbl phis acc k t :: hitB jn k t :: missB wk k t ::
      stage jn wk ph n (k + 1) (t + 5) (jpLabel k) (ph k t) (nextI k t o) (.reg (varReg (V k 9) (t + 4)))

/-- What the generator recorded about the join point of chunk `u`. -/
structure IsJp (J : JPInfo) (u t : Nat) : Prop where
  uid : J.uid = u
  params : J.params = [{ id := V u 4, ty := i64 }]
  inc : J.incoming = [(blkLabel (2 * u + 2), [.reg (varReg (V u 7) (t + 2))]), (blkLabel (2 * u + 2 + 1), [.reg (varReg (V u 8) (t + 3))])]
  back : J.backedge = []

def Joins : Nat → Nat → Nat → List JPInfo → Prop
  | 0, _, _, l => l = []
  | n + 1, k, t, l => ∃ J l', l = J :: l' ∧ IsJp J k t ∧ Joins n (k + 1) (t + 5) l'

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
def Chunks (st : LowerState) (k n : Nat) : Prop := ∀ j, k ≤ j → j < k + n →
  st.lookupVar? (V j 1) = some (.obj, .reg (cR j)) ∧ st.lookupVar? (V j 2) = some (.obj, .reg (aR j)) ∧
  st.lookupVar? (V j 3) = some (.scalar .i32, .reg (sR j))

theorem look_ne {st : LowerState} {x y : VarId} {t : LNIRType} {o : Operand} (h : y ≠ x) :
    (st.bindVar x t o).lookupVar? y = st.lookupVar? y := by rw [lookupVar_bindVar, ite_eq_right h]
theorem look_eq {st : LowerState} {x : VarId} {t : LNIRType} {o : Operand} :
    (st.bindVar x t o).lookupVar? x = some (t, o) := by rw [lookupVar_bindVar, ite_eq_left rfl]

/-- The state in which the join point of chunk `k` is lowered. -/
def inJp (st : LowerState) (old : List JPInfo) (J : JPInfo) (k x : Nat) : LowerState :=
  { st with allJps := old ++ [{ J with elaborated := true }], varTys := J.capVars, varOps := J.capOps,
            activeJps := J.capActiveJps, countdownUid := none, fastArmUid := none }.bindVar x i64 (.reg (jpPhiReg k x))

theorem drain_one {s s2 : LowerState} {old : List JPInfo} {J : JPInfo} {k x B C : Nat}
    (hj : s.allJps = old ++ [J]) (ho : ∀ I ∈ old, I.uid < k ∧ I.elaborated = true) (hu : J.uid = k)
    (hp : J.params = [{ id := x, ty := i64 }]) (hi : J.incoming.isEmpty = false) (he : J.elaborated = false) (hf : s.fastArmUid = none)
    (h : drainDeferredJPs (.int .i64) B C s = some s2) :
    ∃ s3 B', lowerCodeCFG (.int .i64) C (jpLabel k) [] [] (inJp s old J k x) J.body = some s3 ∧
      drainDeferredJPs (.int .i64) B' C s3 = some s2 := by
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

theorem collect_code (e : LeanNative.Replace.Exp) (W : Nat) (d : Decl) : ∀ (n k t : Nat) {lbl : BlockLabel} {acc : List LLVMInstr} {st s1 s2 : LowerState} {x : VarId} {o : Operand} {F B C : Nat},
    At st k t → Chunks st k n → st.lookupVar? x = some (i64, o) → x < 256 * (k + 1) →
    lowerCodeCFG (.int .i64) F lbl [] acc st (collectAll (.sum e) d W (List.range' k n) x) = some s1 →
    drainDeferredJPs (.int .i64) B C s1 = some s2 →
    s2.blocks = st.blocks ++ stage "thread_join" d.name (fun _ _ => []) n k t lbl [] acc o ∧
      ∃ l, s2.allJps = st.allJps ++ l ∧ Joins n k t l := by
  intro n
  induction n with
  | zero =>
    intro k t lbl acc st s1 s2 x o F B C ha _ hx _ h1 h2
    obtain rfl := peel_ret hx h1
    obtain rfl := drain_done (s := st.addBlock _) (fun J hJ => (ha.jps J hJ).2) h2
    exact ⟨rfl, [], by simp [LowerState.addBlock], rfl⟩
  | succ n ih =>
    intro k t lbl acc st s1 s2 x o F B C ha hc hx hlt h1 h2
    obtain ⟨c1, c2, c3⟩ := hc k (Nat.le_refl _) (by omega)
    obtain ⟨vt, vo, act, jps, bls, ex, ls, es, nt, nb, nj, ar, cw, fa⟩ := st
    obtain ⟨e1, e2, e3, e4, e5, e6, hj⟩ := ha
    dsimp only at e1 e2 e3 e4 e5 e6 hj
    subst e1 e2 e3 e4 e5 e6
    rw [List.range'_succ] at h1
    unfold collectAll at h1
    simp only [Plan.join, LeanNative.Replace.Exp.code, LeanNative.Replace.Op.prim] at h1
    obtain ⟨F, h1⟩ := peel_jp rfl rfl h1
    generalize hb : (Code.rcDec (V nj 1) 1 <| .rcDec (V nj 2) 1 <| .letOp (V nj 9) i64 (.add .i64) [x, V nj 4] <|
      collectAll (.sum e) d W (List.range' (nj + 1) n) (V nj 9)) = body at h1
    flat at h1
    replace c1 : lk vt vo (V nj 1) = _ := c1
    replace c2 : lk vt vo (V nj 2) = _ := c2
    replace c3 : lk vt vo (V nj 3) = _ := c3
    replace hx : lk vt vo x = _ := hx
    obtain ⟨F1, F2, s5, hA, hD⟩ := (fun hx => peel_cases (o := .reg (sR nj)) hx h1) c3
    flat at hA
    obtain ⟨_, e1, hA⟩ := (fun hx => peel_call (args_one (t := .obj) (o := .reg (cR nj)) hx) hA) c1
    flat at hA
    obtain ⟨_, e2, hA⟩ := (fun hx => peel_get (r := cR nj) hx (by decide) hA) ((lk_ne (V_ne (by decide) (by decide) (by decide))).trans c1)
    flat at hA
    replace hA := (fun hy => peel_jmp (k := nj) (x := V nj 4) (o := .reg (varReg (V nj 7) (nt + 2))) (old := jps) rfl rfl
      (fun I hI => (hj I hI).1) rfl rfl rfl hy hA) lk_eq
    flat at hA
    subst hA
    flat at hD
    obtain ⟨_, e3, hD⟩ := (fun hx => peel_call (args_one (t := .obj) (o := .reg (aR nj)) hx) hD) c2
    flat at hD
    replace hD := (fun hy => peel_jmp (k := nj) (x := V nj 4) (o := .reg (varReg (V nj 8) (nt + 3))) (old := jps) rfl rfl
      (fun I hI => (hj I hI).1) rfl rfl rfl hy hD) lk_eq
    flat at hD
    subst hD
    obtain ⟨s3, B', h1, h9⟩ := (fun a b c d e => drain_one (k := nj) (x := V nj 4) (old := jps) a hj b c d e rfl h2) rfl rfl rfl rfl rfl
    flat at h1
    subst hb
    obtain ⟨_, e4, h1⟩ := (fun hx => peel_dec (r := cR nj) hx h1) ((lk_ne (V_ne (by decide) (by decide) (by decide))).trans c1)
    flat at h1
    obtain ⟨_, e5, h1⟩ := (fun hx => peel_dec (r := aR nj) hx h1) ((lk_ne (V_ne (by decide) (by decide) (by decide))).trans c2)
    flat at h1
    have x4 : x ≠ V nj 4 := by
      have : x ≠ 256 * (nj + 1) + 4 := Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _))
      exact this
    obtain ⟨_, h1⟩ := (fun hx hy => peel_add (oa := o) (ob := .reg (jpPhiReg nj (V nj 4))) hx hy h1) ((lk_ne x4).trans hx) lk_eq
    flat at h1
    obtain ⟨b, l, j, J⟩ := (fun ha hc hx hl => ih (nj + 1) (nt + 5) (o := .reg (varReg (V nj 9) (nt + 4))) ha hc hx hl h1 h9) (by
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun I hI => ?_⟩
        rcases List.mem_append.mp hI with hI | hI
        · exact ⟨Nat.lt_succ_of_lt (hj I hI).1, (hj I hI).2⟩
        · obtain rfl := List.mem_singleton.mp hI
          exact ⟨Nat.lt_succ_self _, rfl⟩)
      (by
        intro j j1 j2
        obtain ⟨c1, c2, c3⟩ := hc j (by omega) (by omega)
        refine ⟨?_, ?_, ?_⟩
        · exact (lk_ne (V_ne (by decide) (by decide) (by decide))).trans ((lk_ne (V_ne (by decide) (by decide) (by decide))).trans c1)
        · exact (lk_ne (V_ne (by decide) (by decide) (by decide))).trans ((lk_ne (V_ne (by decide) (by decide) (by decide))).trans c2)
        · exact (lk_ne (V_ne (by decide) (by decide) (by decide))).trans ((lk_ne (V_ne (by decide) (by decide) (by decide))).trans c3))
      lk_eq (by have : 256 * (nj + 1) + 9 < 256 * (nj + 1 + 1) := by omega
                exact this)
    refine ⟨b.trans ?_, _ :: l, j.trans (by rw [← List.append_cons]), _, l, rfl, ⟨rfl, rfl, rfl, rfl⟩, J⟩
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl

end ThreadRules.LL
