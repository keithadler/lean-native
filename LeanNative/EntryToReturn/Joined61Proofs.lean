import LeanNative.EntryToReturn.Joined61Spec
namespace Joined61
open Sym
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem tiling_proved : TilingProp := by unfold TilingProp; decide +kernel

theorem unsupported_proved : UnsupportedProp := by
  intro e i s h
  unfold step
  simp only [h, ite_true]

theorem excluded_proved : ExcludedProp := by
  rintro d frame n s hn h ⟨_,_,_,mi,own⟩
  rw [Own, ite_eq_right (Nat.not_lt.mpr hn)] at own
  obtain ⟨⟨c,hc,_⟩,_⟩ := own
  obtain ⟨_,_,_,_,_,_,lo,hi,eqn,_⟩ := mi.2.2.2.2.2.2 _ _ hc
  rw [BitVec.toInt, eqn] at h
  split at h <;> omega

theorem relocation_proved : RelocationProp := by
  simp only [RelocationProp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Plan]
  decide +kernel

#print axioms tiling_proved
#print axioms unsupported_proved
#print axioms excluded_proved
#print axioms relocation_proved

theorem listed : ∀ x ∈ listing, 1 ≤ width x.2 ∧ width x.2 ≤ 15 ∧
    slice code x.1 (width x.2) = be (width x.2) x.2 ∧
    decodeEdge code x.1 = (edges.lookup x.1).getD (.fall (next x.1)) := by decide +kernel

theorem branches : ∀ x ∈ edges, decodeEdge code x.1 = x.2 := by decide +kernel

def tiles (a : Nat) : List (Nat × Nat) → Bool
  | [] => a == 376
  | (p,_) :: ps => a == p && p < next p && (listing.lookup p).isSome && tiles (next p) ps

theorem cover (xs : List (Nat × Nat)) (a i : Nat) (h : tiles a xs = true) :
    (∀ x ∈ xs, a ≤ x.1) ∧ (a ≤ i → i < 376 → ∃ p, (listing.lookup p).isSome ∧
      p ≤ i ∧ i < next p ∧ ∀ x ∈ xs, x.1 ≤ i → i < next x.1 → x.1 = p) := by
  induction xs generalizing a with
  | nil => simp [tiles] at h; simp [h]; omega
  | cons x xs ih =>
    obtain ⟨p,v⟩ := x
    simp only [tiles, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl,hp⟩,hl⟩,ht⟩ := h
    obtain ⟨lb,ind⟩ := ih _ ht
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_of_lt hp) (lb _ hx)
    intro ai hi
    by_cases lt : i < next a
    · refine ⟨a,hl,ai,lt,?_⟩
      intro x hx le _
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      exact False.elim (Nat.not_lt.mpr (Nat.le_trans (lb _ hx) le) lt)
    obtain ⟨p,lp,pi,ip,uniq⟩ := ind (Nat.le_of_not_lt lt) hi
    refine ⟨p,lp,pi,ip,?_⟩
    intro x hx le hi'
    rcases List.mem_cons.mp hx with rfl | hx
    · exact False.elim (lt hi')
    exact uniq _ hx le hi'

theorem lookup_mem {α : Type} {xs : List (Nat × α)} {p : Nat} {v : α}
    (h : xs.lookup p = some v) : (p,v) ∈ xs := by
  obtain ⟨l,r,rfl,_⟩ := List.lookup_eq_some_iff.mp h
  simp

theorem edge_proved : EdgeProp := by
  refine ⟨by decide +kernel, fun p v h => listed (p,v) h, fun p v h => branches (p,v) h, ?_⟩
  intro i hi
  obtain ⟨p,hp,pi,ip,un⟩ := (cover listing 0 i (by decide +kernel)).2 (Nat.zero_le _) hi
  refine ⟨p,hp,pi,ip,?_⟩
  intro q hq
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hq
  exact un (q,v) (lookup_mem hv)

theorem siteFacts : ∀ x ∈ sites, resolve linked x.1 = some x.2 ∧
    bindingCheck linked x.1 = .accept ∧ domainCheck linked x.1 = .accept := by decide +kernel

theorem binding_proved : BindingProp := by
  refine ⟨by unfold Plan; decide +kernel, by decide +kernel, fun p f h => siteFacts (p,f) h, ?_⟩
  intro e s f h
  obtain ⟨hr,hb,hd⟩ := siteFacts (s.pc,f) (lookup_mem h)
  change resolve linked s.pc = some f at hr
  change bindingCheck linked s.pc = .accept at hb
  change domainCheck linked s.pc = .accept at hd
  simp [invokeChecked,hb,hd,hr]

#print axioms edge_proved
#print axioms binding_proved

theorem step121 (e : RuntimeEnv) (s : State) (h : s.pc = 121) :
    step e linked s = .more {s with pc := 124, r := setReg s.r 14 (s.r 14 >>> 1)} := by
  unfold step
  simp only [h, show dead 121 = false by decide, Bool.false_eq_true, ite_false,
    show listing.lookup 121 = some 0x49d1ee by decide +kernel,
    show slice linked.text 121 (width 0x49d1ee) = be (width 0x49d1ee) 0x49d1ee by decide +kernel,
    ne_eq, not_true_eq_false, false_and, show decodeEdge linked.text 121 = .fall 124 by decide +kernel,
    show ¬182 ≤ 121 by decide, advance, show next 121 = 124 by decide +kernel]

theorem fall {e : RuntimeEnv} {s : State} {p : Nat} (h : s.pc = p) (v q : Nat) (bs : Bytes)
    (cert : dead p = false ∧ listing.lookup p = some v ∧ slice linked.text p (width v) = be (width v) v ∧
      decodeEdge linked.text p = .fall q ∧ 182 ≤ p ∧ be (width v) v = bs) :
    step e linked s = scalarFall s bs := by
  obtain ⟨a,b,c,d,f,g⟩ := cert
  unfold step
  simp only [h,a,b,c,d,f,g,Bool.false_eq_true,ite_false,ite_true,ne_eq,not_true_eq_false,false_and]

macro "ins" name:ident p:num v:num q:num bs:term "=>" out:term : command =>
  `(theorem $name (e : RuntimeEnv) (s : State) (h : s.pc = $p) :
      step e linked s = .more ($out s) := by
    have a := @fall e s $p h $v $q $bs (by decide +kernel)
    refine a.trans ?_
    have hn : next s.pc = $q := by rw [h]; decide +kernel
    change StepOutcome.more {($out s) with pc := next s.pc} = _
    rw [hn])
theorem step288 (e : RuntimeEnv) (s : State) (h : s.pc = 288) :
    step e linked s = .more {s with pc := 292, r := setReg s.r 9 (s.r 7+s.r 3)} := by
  have a := @fall e s 288 h 0x4c8d0c1f 292 [76,141,12,31] (by decide +kernel)
  refine a.trans ?_
  change advance s (setReg s.r 9 (s.r 7+s.r 3)) = _
  simp only [advance,h, show next 288 = 292 by decide +kernel]

ins step292 292 0x4d01c1 295 [77,1,193] => (fun s : State => {s with pc := 295, r := setReg s.r 9 (s.r 9+s.r 8)})

macro "movpc" name:ident p:num v:num q:num bs:term:max j:num x:term : command =>
  `(ins $name $p $v $q $bs => (fun s : State => {s with pc := $q, r := setReg s.r $j ($x s.r)}))
movpc s182 182 0x4c89f0 185 [76,137,240] 0 (fun r : Reg => r 14)
movpc s185 185 0x4c89f7 188 [76,137,247] 7 (fun r : Reg => r 14)
ins s188 188 0x4883e003 192 [72,131,224,3] => (fun s : State => {s with pc := 192, r := setReg s.r 0 (s.r 0 &&& 3), flag := ((s.r 0 &&& 3) == 0)})
ins s194 194 0x66666666662e0f1f840000000000 208 [102,102,102,102,102,46,15,31,132,0,0,0,0,0] => (fun s : State => {s with pc := 208})
movpc s208 208 0x4889d9 211 [72,137,217] 1 (fun r : Reg => r 3)
movpc s211 211 0x4801fb 214 [72,1,251] 3 (fun r : Reg => r 3+r 7)
ins s214 214 0x48ffcf 217 [72,255,207] => (fun s : State => {s with pc := 217, r := setReg s.r 7 (s.r 7-1), flag := (s.r 7 == 1)})
movpc s217 217 0x48c1e305 221 [72,193,227,5] 3 (fun r : Reg => r 3 <<< 5)
movpc s221 221 0x4883c3e0 225 [72,131,195,224] 3 (fun r : Reg => r 3-32)
movpc s225 225 0x4831cb 228 [72,49,203] 3 (fun r : Reg => r 3 ^^^ r 1)
ins s228 228 0x48ffc8 231 [72,255,200] => (fun s : State => {s with pc := 231, r := setReg s.r 0 (s.r 0-1), flag := (s.r 0 == 1)})
ins s233 233 0x4983fe04 237 [73,131,254,4] => (fun s : State => {s with pc := 237, flag := decide (s.r 14 < 4)})
movpc s239 239 0x4889f8 242 [72,137,248] 0 (fun r : Reg => r 7)
movpc s242 242 0x48f7d8 245 [72,247,216] 0 (fun r : Reg => -r 0)
movpc s245 245 0x488d4ffc 249 [72,141,79,252] 1 (fun r : Reg => r 7-4)
def bias : W := w (2^59-3)
movpc s249 249 0x49b8fdffffffffffff07 259 [73,184,253,255,255,255,255,255,255,7] 8 (fun _ : Reg => bias)
movpc s259 259 0x4a8d1407 263 [74,141,20,7] 2 (fun r : Reg => r 7+r 8)
movpc s263 263 0x4a8d3407 267 [74,141,52,7] 6 (fun r : Reg => r 7+r 8)
movpc s267 267 0x48ffc6 270 [72,255,198] 6 (fun r : Reg => r 6+1)
movpc s270 270 0x4c01c7 273 [76,1,199] 7 (fun r : Reg => r 7+r 8)
movpc s273 273 0x4883c702 277 [72,131,199,2] 7 (fun r : Reg => r 7+2)
movpc s277 277 0x4531c0 280 [69,49,192] 8 (fun _ : Reg => 0)
ins s280 280 0x0f1f840000000000 288 [15,31,132,0,0,0,0,0] => (fun s : State => {s with pc := 288})
movpc s295 295 0x49c1e105 299 [73,193,225,5] 9 (fun r : Reg => r 9 <<< 5)
movpc s299 299 0x4931d9 302 [73,49,217] 9 (fun r : Reg => r 9 ^^^ r 3)
movpc s302 302 0x4e8d1406 306 [78,141,20,6] 10 (fun r : Reg => r 6+r 8)
movpc s306 306 0x4d01ca 309 [77,1,202] 10 (fun r : Reg => r 10+r 9)
movpc s309 309 0x49c1e205 313 [73,193,226,5] 10 (fun r : Reg => r 10 <<< 5)
movpc s313 313 0x4d31ca 316 [77,49,202] 10 (fun r : Reg => r 10 ^^^ r 9)
movpc s316 316 0x4e8d0c02 320 [78,141,12,2] 9 (fun r : Reg => r 2+r 8)
movpc s320 320 0x4d01d1 323 [77,1,209] 9 (fun r : Reg => r 9+r 10)
movpc s323 323 0x49c1e105 327 [73,193,225,5] 9 (fun r : Reg => r 9 <<< 5)
movpc s327 327 0x4d31d1 330 [77,49,209] 9 (fun r : Reg => r 9 ^^^ r 10)
movpc s330 330 0x4a8d1c01 334 [74,141,28,1] 3 (fun r : Reg => r 1+r 8)
movpc s334 334 0x4c01cb 337 [76,1,203] 3 (fun r : Reg => r 3+r 9)
movpc s337 337 0x48c1e305 341 [72,193,227,5] 3 (fun r : Reg => r 3 <<< 5)
movpc s341 341 0x4c31cb 344 [76,49,203] 3 (fun r : Reg => r 3 ^^^ r 9)
movpc s344 344 0x4983c0fc 348 [73,131,192,252] 8 (fun r : Reg => r 8-4)
ins s348 348 0x4c39c0 351 [76,57,192] => (fun s : State => {s with pc := 351, flag := (s.r 0 == s.r 8)})
movpc s353 353 0x4889d8 356 [72,137,216] 0 (fun r : Reg => r 3)
macro "popPc" name:ident p:num v:num q:num bs:term:max j:num : command =>
  `(ins $name $p $v $q $bs => (fun s : State => {s with pc := $q, r := setReg (setReg s.r $j (w (read s.mem (s.r 4).toNat 8))) 4 (s.r 4+8)}))
popPc s356 356 0x5b 357 [91] 3
popPc s357 357 0x415e 359 [65,94] 14
popPc s359 359 0x415f 361 [65,95] 15

macro "control" name:ident p:num v:num edge:term:max op:num "=>" out:term : command =>
  `(theorem $name (e : RuntimeEnv) (s : State) (h : s.pc = $p) :
      step e linked s = ($out s) := by
    unfold step
    simp only [h, show dead $p = false by decide, Bool.false_eq_true, ite_false,
      show listing.lookup $p = some $v by decide +kernel,
      show slice linked.text $p (width $v) = be (width $v) $v by decide +kernel,
      ne_eq, not_true_eq_false, false_and, show decodeEdge linked.text $p = $edge by decide +kernel,
      show linked.text[$p]? = some $op by decide +kernel, Option.some.injEq,
      ite_true, advance, show next $p = $p + width $v by decide +kernel] <;> rfl)
macro "forkPc" name:ident p:num v:num op:num q:num a:num : command =>
  `(control $name $p $v (.fork $q $a) $op => (fun s : State => StepOutcome.more {s with pc := if (if $op = 117 then !s.flag else s.flag) then $q else $a}))
forkPc s127 127 0x7535 117 182 129
forkPc s192 192 0x7427 116 233 194
forkPc s231 231 0x75e7 117 208 233
forkPc s237 237 0x7272 114 353 239
forkPc s351 351 0x75bf 117 288 353
control s129 129 0xe9db000000 (.jump 353) 233 => (fun s : State => StepOutcome.more {s with pc := 353})
control s124 124 0x4d85f6 (.fall 127) 77 => (fun s : State => StepOutcome.more {s with pc := 127, flag := (s.r 14 == 0)})
control s361 361 195 (.ret) 195 => (fun s : State => StepOutcome.returned {s with r := setReg s.r 4 (s.r 4+8)} (w (read s.mem (s.r 4).toNat 8)))

variable {e : RuntimeEnv} {s t u : State} {xs ys : List Nat}
theorem Path.cat (a : Path e linked s xs t) (b : Path e linked t ys u) : Path e linked s (xs ++ ys) u := by
  induction b with
  | refl => simpa using a
  | snoc _ h ih => rw [← List.append_assoc]; exact ih.snoc h

def Stable (s t : State) : Prop := t.mem = s.mem ∧ t.heap = s.heap ∧ t.log = s.log ∧
  t.r 4 = s.r 4 ∧ t.r 5 = s.r 5 ∧ t.r 12 = s.r 12 ∧ t.r 13 = s.r 13 ∧ t.r 14 = s.r 14
theorem Stable.trans (a : Stable s t) (b : Stable t u) : Stable s u := by
  unfold Stable at *; grind
macro "stable_rfl" : tactic => `(tactic| exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)

theorem wn {n : Nat} (h : n < B) : (w n).toNat = n := by
  unfold B at h
  exact Nat.mod_eq_of_lt (by omega : n < 2^64)
theorem winc (n : Nat) : w (n+1) = w n + 1 := BitVec.ofNat_add n 1
theorem wz {n : Nat} (h : n < B) : (w n == 0) = decide (n = 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj,wn h]; rfl
theorem remMix (a : W) (n : Nat) : (((a+w (n+1)) <<< 5)-32) ^^^ a = mix a n := by
  rw [mix,BitVec.xor_comm, winc, ← BitVec.add_assoc, BitVec.shiftLeft_eq_mul_twoPow,
      BitVec.add_mul, BitVec.shiftLeft_eq_mul_twoPow]
  exact congrArg (fun x => a ^^^ x) (BitVec.add_sub_cancel _ 32)

theorem remStep (e : RuntimeEnv) (s : State) (p : s.pc = 208) (m k : Nat)
    (h7 : s.r 7 = w (m+1)) (h0 : s.r 0 = w (k+1)) (hk : k < B) :
    ∃ t, Path e linked s remainderPCs t ∧ Stable s t ∧ t.pc = (if k = 0 then 233 else 208) ∧
      t.r 7 = w m ∧ t.r 0 = w k ∧ t.r 3 = mix (s.r 3) m := by
  have a := (Path.refl (e := e) (i := linked) (start := s)).snoc (s208 e s p)
  have b := ((((((a.snoc (s211 e _ rfl)).snoc (s214 e _ rfl)).snoc (s217 e _ rfl)).snoc
    (s221 e _ rfl)).snoc (s225 e _ rfl)).snoc (s228 e _ rfl)).snoc (s231 e _ rfl)
  rw [p] at b
  refine ⟨_,b,by stable_rfl,?_,?_,?_,?_⟩
  · change (if (!(s.r 0 == 1)) then 208 else 233) = _
    have eq : (w (k+1) == 1) = decide (k = 0) := by
      rw [winc, ← wz hk]; apply Bool.eq_iff_iff.mpr; rw [beq_iff_eq,beq_iff_eq]; grind
    rw [h0,eq]; by_cases z : k = 0 <;> simp [z]
  · change s.r 7 - 1 = _; rw [h7,winc,BitVec.add_sub_cancel]
  · change s.r 0 - 1 = _; rw [h0,winc,BitVec.add_sub_cancel]
  · change (((s.r 3+s.r 7) <<< 5)-32) ^^^ s.r 3 = _; rw [h7,remMix]

theorem biased (a : W) (n : Nat) (x : W) (h : x = w n + w (2^59)) :
    ((x+a) <<< 5) ^^^ a = mix a n := by
  have eq : x+a = a+w n + w (2^59) := by grind
  rw [eq,mix,BitVec.xor_comm,BitVec.shiftLeft_eq_mul_twoPow,BitVec.add_mul,
    show w (2^59) * BitVec.twoPow 64 5 = 0#64 by decide +kernel, BitVec.add_zero,
    BitVec.shiftLeft_eq_mul_twoPow]

def QuadInv (s : State) (m : Nat) : Prop :=
  s.r 1+s.r 8 = w m-4 ∧ s.r 2+s.r 8 = w m+bias ∧ s.r 6+s.r 8 = w m+bias+1 ∧
  s.r 7+s.r 8 = w m+bias+2 ∧ s.r 8-s.r 0 = w m
def four (a : W) (m : Nat) := mix (mix (mix (mix a (m+3)) (m+2)) (m+1)) m

theorem quadStep (e : RuntimeEnv) (s : State) (p : s.pc = 288) (m : Nat)
    (hi : QuadInv s (m+4)) (hm : m < B) :
    ∃ t, Path e linked s quadPCs t ∧ Stable s t ∧ t.pc = (if m = 0 then 353 else 288) ∧
      QuadInv t m ∧ t.r 3 = four (s.r 3) m := by
  have a := (Path.refl (e := e) (i := linked) (start := s)).snoc (step288 e s p)
  have b := ((((a.snoc (step292 e _ rfl)).snoc (s295 e _ rfl)).snoc (s299 e _ rfl)).snoc (s302 e _ rfl)).snoc (s306 e _ rfl)
  have c := ((((b.snoc (s309 e _ rfl)).snoc (s313 e _ rfl)).snoc (s316 e _ rfl)).snoc (s320 e _ rfl)).snoc (s323 e _ rfl)
  have d := (((c.snoc (s327 e _ rfl)).snoc (s330 e _ rfl)).snoc (s334 e _ rfl)).snoc (s337 e _ rfl)
  have f := (((d.snoc (s341 e _ rfl)).snoc (s344 e _ rfl)).snoc (s348 e _ rfl)).snoc (s351 e _ rfl)
  rw [p] at f
  obtain ⟨i1,i2,i6,i7,i8⟩ := hi
  have inc : w (m+4) = w m + 4 := BitVec.ofNat_add m 4
  have bi : bias = w (2^59)-3 := by decide +kernel
  have x7 : s.r 7 + s.r 8 = w (m+3)+w (2^59) := by rw [show w (m+3) = w m + 3 from BitVec.ofNat_add m 3]; grind
  have x6 : s.r 6 + s.r 8 = w (m+2)+w (2^59) := by rw [show w (m+2) = w m + 2 from BitVec.ofNat_add m 2]; grind
  have x2 : s.r 2 + s.r 8 = w (m+1)+w (2^59) := by rw [winc]; grind
  have x1 : s.r 1 + s.r 8 = w m := by grind
  refine ⟨_,f,by stable_rfl,?_,?_,?_⟩
  · change (if (!(s.r 0 == s.r 8-4)) then 288 else 353) = _
    have eq : (s.r 0 == s.r 8-4) = decide (m = 0) := by
      rw [← wz hm]; apply Bool.eq_iff_iff.mpr; rw [beq_iff_eq,beq_iff_eq]; grind
    rw [eq]; by_cases z : m = 0 <;> simp [z]
  · change s.r 1+(s.r 8-4) = w m-4 ∧ s.r 2+(s.r 8-4) = w m+bias ∧ s.r 6+(s.r 8-4) = w m+bias+1 ∧
      s.r 7+(s.r 8-4) = w m+bias+2 ∧ s.r 8-4-s.r 0 = w m
    grind
  · have eq : s.r 7+s.r 3+s.r 8 = s.r 7+s.r 8+s.r 3 := by grind
    let a1 := ((s.r 7+s.r 3+s.r 8) <<< 5) ^^^ s.r 3
    let a2 := ((s.r 6+s.r 8+a1) <<< 5) ^^^ a1
    let a3 := ((s.r 2+s.r 8+a2) <<< 5) ^^^ a2
    change ((s.r 1+s.r 8+a3) <<< 5) ^^^ a3 = _
    dsimp only [a3,a2,a1]
    rw [eq,biased _ _ _ x7,biased _ _ _ x6,biased _ _ _ x2,x1,BitVec.xor_comm,BitVec.add_comm (w m)]
    rfl

theorem quads (e : RuntimeEnv) (k : Nat) (s : State) (p : s.pc = if k = 0 then 353 else 288)
    (hi : QuadInv s (4*k)) (hm : 4*k < B) :
    ∃ t, Path e linked s (List.replicate k quadPCs).flatten t ∧ Stable s t ∧ t.pc = 353 ∧
      t.r 3 = countdown (4*k) (s.r 3) := by
  induction k generalizing s with
  | zero => exact ⟨s,.refl,by stable_rfl,p,rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ] at hi hm ⊢
    obtain ⟨u,a,b,c,d,f⟩ := quadStep e s p (4*k) hi (by omega)
    have cp : u.pc = if k = 0 then 353 else 288 := by simpa only [show 4*k = 0 ↔ k = 0 by omega] using c
    obtain ⟨t,g,h,i,j⟩ := ih u cp d (by omega)
    rw [List.replicate_succ,List.flatten_cons]
    exact ⟨t,a.cat g,b.trans h,i,by rw [j,f]; rfl⟩

theorem rems (e : RuntimeEnv) (k m : Nat) (s : State) (p : s.pc = if k = 0 then 233 else 208)
    (h7 : s.r 7 = w (m+k)) (h0 : s.r 0 = w k) (hm : m+k < B) :
    ∃ t, Path e linked s (List.replicate k remainderPCs).flatten t ∧ Stable s t ∧ t.pc = 233 ∧
      t.r 7 = w m ∧ countdown m (t.r 3) = countdown (m+k) (s.r 3) := by
  induction k generalizing s with
  | zero => exact ⟨s,.refl,by stable_rfl,p,h7,rfl⟩
  | succ k ih =>
    obtain ⟨u,a,b,c,d,f,g⟩ := remStep e s p (m+k) k h7 h0 (by omega)
    obtain ⟨t,j,l,o,r,v⟩ := ih u c d f (by omega)
    rw [List.replicate_succ,List.flatten_cons]
    exact ⟨t,a.cat j,b.trans l,o,r,by rw [v,g]; rfl⟩

theorem setupQ (e : RuntimeEnv) (s : State) (p : s.pc = 239) (m : Nat) (h7 : s.r 7 = w m) :
    ∃ t, Path e linked s [239,242,245,249,259,263,267,270,273,277,280] t ∧ Stable s t ∧
      t.pc = 288 ∧ QuadInv t m ∧ t.r 3 = s.r 3 := by
  have a := (Path.refl (e := e) (i := linked) (start := s)).snoc (s239 e s p)
  have b := ((((a.snoc (s242 e _ rfl)).snoc (s245 e _ rfl)).snoc (s249 e _ rfl)).snoc (s259 e _ rfl)).snoc (s263 e _ rfl)
  have c := ((((b.snoc (s267 e _ rfl)).snoc (s270 e _ rfl)).snoc (s273 e _ rfl)).snoc (s277 e _ rfl)).snoc (s280 e _ rfl)
  rw [p] at c
  refine ⟨_,c,by stable_rfl,rfl,?_,rfl⟩
  change s.r 7-4+0 = w m-4 ∧ s.r 7+bias+0 = w m+bias ∧ s.r 7+bias+1+0 = w m+bias+1 ∧
    s.r 7+bias+2+0 = w m+bias+2 ∧ 0 - -s.r 7 = w m
  grind

theorem mask (n : Nat) (hn : n < B) : w n &&& 3 = w (n%4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,wn hn,wn (by omega : n%4 < B)]
  exact Nat.and_two_pow_sub_one_eq_mod n 2

theorem body (e : RuntimeEnv) (s : State) (p : s.pc = 182) (n : Nat) (hn : n < B) (h : s.r 14 = w n) :
    ∃ t, Path e linked s (bodyPCs n) t ∧ Stable s t ∧ t.pc = 353 ∧ t.r 3 = countdown n (s.r 3) := by
  have a := (Path.refl (e := e) (i := linked) (start := s)).snoc (s182 e s p)
  have b := ((a.snoc (s185 e _ rfl)).snoc (s188 e _ rfl)).snoc (s192 e _ rfl)
  rw [p] at b
  let m := 4*(n/4)
  have de : m+n%4 = n := by unfold m; omega
  have pre : ∃ t, Path e linked s ([182,185,188,192] ++
      (if n%4 = 0 then [] else [194] ++ (List.replicate (n%4) remainderPCs).flatten)) t ∧
      Stable s t ∧ t.pc = 233 ∧ t.r 7 = w m ∧ countdown m (t.r 3) = countdown n (s.r 3) := by
    have base : ∃ t, Path e linked s [182,185,188,192] t ∧ Stable s t ∧
        t.pc = (if n%4 = 0 then 233 else 194) ∧ t.r 7 = w n ∧ t.r 0 = w (n%4) ∧ t.r 3 = s.r 3 := by
      refine ⟨_,b,by stable_rfl,?_,h,?_,rfl⟩
      · change (if ((s.r 14 &&& 3) == 0) then 233 else 194) = _
        rw [h,mask n hn,wz (by omega : n%4 < B)]; simp
      · change s.r 14 &&& 3 = _; rw [h,mask n hn]
    obtain ⟨t,pt,st,pc,r7,r0,r3⟩ := base
    split
    next z =>
      rw [ite_eq_left z] at pc
      rw [show m = n by omega]
      exact ⟨t,pt,st,pc,r7,by rw [r3]⟩
    next z =>
      rw [ite_eq_right z] at pc
      have a' := pt.snoc (s194 e _ pc)
      rw [pc] at a'
      obtain ⟨u,pu,su,cu,ru,vu⟩ := rems e (n%4) m {t with pc := 208} (by simp [z]) (by rw [de]; exact r7) r0 (by omega)
      rw [← List.append_assoc]
      exact ⟨u,a'.cat pu,st.trans su,cu,ru,by rw [vu,de]; change countdown n (t.r 3) = _; rw [r3]⟩
  obtain ⟨t,pt,st,pc,r7,val⟩ := pre
  have c := ((Path.refl (e := e) (i := linked) (start := t)).snoc (s233 e t pc)).snoc (s237 e _ rfl)
  rw [pc] at c
  have test : ∃ u, Path e linked t [233,237] u ∧ Stable t u ∧ u.pc = (if n < 4 then 353 else 239) ∧
      u.r 7 = w m ∧ u.r 3 = t.r 3 := by
    refine ⟨_,c,by stable_rfl,?_,r7,rfl⟩
    change (if decide (t.r 14 < 4) then 353 else 239) = _
    simp only [st.2.2.2.2.2.2.2,h,decide_eq_true_eq,BitVec.lt_def,wn hn]; rfl
  obtain ⟨u,pu,su,cu,ru,vu⟩ := test
  unfold bodyPCs
  by_cases z : n < 4
  · rw [ite_eq_left z, List.append_nil]
    rw [ite_eq_left z] at cu
    rw [show m = 0 by unfold m; omega] at val
    exact ⟨u,pt.cat pu,st.trans su,cu,vu.trans val⟩
  rw [ite_eq_right z]
  rw [ite_eq_right z] at cu
  obtain ⟨v,pv,sv,cv,iv,vv⟩ := setupQ e u cu m ru
  obtain ⟨x,px,sx,cx,vx⟩ := quads e (n/4) v (by rw [ite_eq_right (by omega : n/4 ≠ 0)]; exact cv) iv (by omega)
  exact ⟨x,(pt.cat pu).cat (pv.cat px),(st.trans su).trans (sv.trans sx),cx,by rw [vx,vv,vu]; exact val⟩

theorem unbox (n : Nat) (hn : n < B) : box n >>> 1 = w n := by
  apply BitVec.eq_of_toNat_eq
  unfold B at hn
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,wn hn]
  change (2*n+1)%2^64 / 2 = n
  omega

def Pres (s t : State) : Prop := t.mem = s.mem ∧ t.heap = s.heap ∧ t.log = s.log ∧
  t.r 4 = s.r 4 ∧ t.r 5 = s.r 5 ∧ t.r 12 = s.r 12 ∧ t.r 13 = s.r 13
theorem tagged (e : RuntimeEnv) (s : State) (p : s.pc = 121) (n : Nat) (hn : n < B) (h : s.r 14 = box n) :
    ∃ t, Path e linked s (taggedPCs n) t ∧ Pres s t ∧ t.pc = 353 ∧ t.r 3 = countdown n (s.r 3) := by
  have a := (Path.refl (e := e) (i := linked) (start := s)).snoc (step121 e s p)
  have b := (a.snoc (s124 e _ rfl)).snoc (s127 e _ rfl)
  rw [p] at b
  have base : ∃ t, Path e linked s [121,124,127] t ∧ Pres s t ∧
      t.pc = (if n = 0 then 129 else 182) ∧ t.r 14 = w n ∧ t.r 3 = s.r 3 := by
    refine ⟨_,b,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_,rfl⟩
    · change (if (!(s.r 14 >>> 1 == 0)) then 182 else 129) = _
      rw [h,unbox n hn,wz hn]; by_cases z : n = 0 <;> simp [z]
    · change s.r 14 >>> 1 = _; rw [h,unbox n hn]
  obtain ⟨t,pt,st,pc,r14,r3⟩ := base
  unfold taggedPCs
  split
  next z =>
    rw [ite_eq_left z] at pc
    have c := pt.snoc (s129 e _ pc)
    rw [pc] at c
    subst n
    exact ⟨_,c,st,rfl,r3⟩
  next z =>
    rw [ite_eq_right z] at pc
    obtain ⟨u,pu,su,cu,vu⟩ := body e t pc n hn r14
    exact ⟨u,pt.cat pu,by unfold Pres at *; unfold Stable at su; grind,cu,by rw [vu,r3]⟩

theorem finish (e : RuntimeEnv) (s : State) (p : s.pc = 353) :
    ∃ t ra, Ends e s returnPCs (.returned t ra) ∧ t.pc = 361 ∧ t.r 0 = s.r 3 ∧
      t.heap = s.heap ∧ t.mem = s.mem ∧ t.log = s.log ∧ t.r 4 = s.r 4 + 32 ∧
      ra = w (read s.mem (s.r 4 + 24).toNat 8) ∧ t.r 3 = w (read s.mem (s.r 4).toNat 8) ∧
      t.r 14 = w (read s.mem (s.r 4+8).toNat 8) ∧ t.r 15 = w (read s.mem (s.r 4+16).toNat 8) ∧
      t.r 5 = s.r 5 ∧ t.r 12 = s.r 12 ∧ t.r 13 = s.r 13 := by
  have a := (Path.refl (e := e) (i := linked) (start := s)).snoc (s353 e s p)
  have b := ((a.snoc (s356 e _ rfl)).snoc (s357 e _ rfl)).snoc (s359 e _ rfl)
  rw [p] at b
  refine ⟨_,_,⟨_,_,b,rfl,s361 e _ rfl⟩,rfl,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl,?_,rfl,rfl,rfl⟩
  · change s.r 4+8+8+8+8 = s.r 4+32; grind
  · change w (read s.mem (s.r 4+8+8+8).toNat 8) = _
    rw [show s.r 4+8+8+8 = s.r 4+24 by grind]
  · change w (read s.mem (s.r 4+8+8).toNat 8) = _
    rw [show s.r 4+8+8 = s.r 4+16 by grind]

theorem scalar_proved : ScalarLaw := by
  intro e s n start
  obtain ⟨t,pt,⟨mt,ht,lt,rt,_⟩,pc,vt⟩ := tagged e start rfl n.val n.isLt rfl
  obtain ⟨u,ra,fin,_,v,h,m,l,r,ret,_⟩ := finish e t pc
  refine ⟨u,ra,?_,v.trans vt,h.trans ht,m.trans mt,l.trans lt,by rw [r,rt]; rfl,by rw [ret,mt,rt]; rfl⟩
  obtain ⟨ez,eu,ev,ec,ed⟩ := fin
  refine ⟨_,eu,pt.cat ev,?_,ed⟩
  rw [ec]; exact (List.append_assoc ..).symm

#print axioms body
#print axioms scalar_proved

theorem Path.front {i : Image} {p : Nat} (a : Path e i s (p::xs) t) :
    p = s.pc ∧ ∃ v, step e i s = .more v ∧ Path e i v xs t := by
  generalize he : p::xs = zs at a
  induction a generalizing p xs with
  | refl => contradiction
  | @snoc ys u t b h ih =>
    cases ys with
    | nil =>
      have eq : s = u := by
        generalize he' : ([] : List Nat) = zs at b
        cases b with
        | refl => rfl
        | snoc => simp at he'
      subst u; cases he
      exact ⟨rfl,_,h,.refl⟩
    | cons q qs =>
      obtain ⟨eq,rfl⟩ := List.cons.inj he
      obtain ⟨rfl,v,d,c⟩ := ih (p := q) (xs := qs) rfl
      exact ⟨eq,v,d,c.snoc h⟩

theorem Path.empty {i : Image} (a : Path e i s [] t) : s = t := by
  generalize he : ([] : List Nat) = zs at a
  cases a with
  | refl => rfl
  | snoc => simp at he

def Terminal (o : StepOutcome) : Prop := ∀ u, o ≠ .more u
theorem deterministic {o : StepOutcome} (a : Path e linked s xs t) (b : step e linked t = o)
    (c : Terminal o) (d : Path e linked s ys u) :
    (∃ z, xs = ys ++ z ∧ Path e linked u z t) := by
  induction ys generalizing s xs with
  | nil => obtain rfl := d.empty; exact ⟨xs,rfl,a⟩
  | cons y ys ih =>
    obtain ⟨rfl,v,h,g⟩ := d.front
    cases xs with
    | nil => obtain rfl := a.empty; exact False.elim (c v (b.symm.trans h))
    | cons x xs =>
      obtain ⟨rfl,w,l,j⟩ := a.front
      obtain rfl := StepOutcome.more.inj (h.symm.trans l)
      obtain ⟨z,rfl,k⟩ := ih j g
      exact ⟨z,rfl,k⟩

theorem successful_correct {d : World} {frame : Store} {n : Nat} {ra : W}
    (a : Ends e s xs (.returned t ra)) (b : Post e d frame n s xs t ra) : Correct e d frame n s := by
  refine ⟨⟨xs,t,ra,a⟩,?_,?_⟩
  · intro ys u rb c
    have hu : xs = ys ∧ StepOutcome.returned t ra = StepOutcome.returned u rb := by
      obtain ⟨ps,pst,ph,rfl,pk⟩ := a
      obtain ⟨qs,qst,qg,rfl,ql⟩ := c
      obtain ⟨pz,rfl,pp⟩ := deterministic ph pk (by intro; simp) qg
      cases pz with
      | nil => obtain rfl := pp.empty; exact ⟨by simp,pk.symm.trans ql⟩
      | cons => obtain ⟨_,pv,phv,_⟩ := pp.front; exact False.elim ((by intro; simp : Terminal (StepOutcome.returned u rb)) pv (ql.symm.trans phv))
    obtain ⟨rfl,eq⟩ := hu
    cases eq; exact b
  · rintro u ⟨ys,g⟩
    obtain ⟨ps,v,h,_,k⟩ := a
    obtain ⟨z,_,p⟩ := deterministic h k (by intro; simp) g
    cases z with
    | nil => obtain rfl := p.empty; exact .inr ⟨_,_,k⟩
    | cons => obtain ⟨_,w,hw,_⟩ := p.front; exact .inl ⟨w,hw⟩

#print axioms successful_correct
theorem consOk (P : StepOutcome → Prop) (b : Bytes) (f : Nat → Bytes → StepOutcome) (g : Nat.hasNotBit 2 b.ctorIdx → StepOutcome)
    (a : ∀ x xs, P (f x xs)) (c : ∀ h, P (g h)) : P (got._sparseCasesOn_1 (motive := fun _ => StepOutcome) b f g) := by
  cases b with
  | nil => exact c (by unfold Nat.hasNotBit; decide)
  | cons x xs => exact a x xs
theorem nilOk (P : StepOutcome → Prop) (b : Bytes) (f : StepOutcome) (g : Nat.hasNotBit 1 b.ctorIdx → StepOutcome)
    (a : P f) (c : ∀ h, P (g h)) : P (got._sparseCasesOn_2 (motive := fun _ => StepOutcome) b f g) := by
  cases b with
  | nil => exact a
  | cons x xs => exact c (by change Nat.hasNotBit 1 1; unfold Nat.hasNotBit; decide)
theorem condOk (P : StepOutcome → Prop) (p : Prop) [Decidable p] (f : p → StepOutcome) (g : ¬p → StepOutcome)
    (a : ∀ h, P (f h)) (c : ∀ h, P (g h)) : P (dite p f g) := by split <;> first | apply a | apply c

theorem logs_grow {i : Image} (h : step e i s = .more t) : s.log.length ≤ t.log.length := by
  have sc (bs : Bytes) : ∀ t, scalarFall s bs = .more t → s.log.length ≤ t.log.length := by
    let P := fun z : StepOutcome => ∀ t, z = .more t → s.log.length ≤ t.log.length
    change P (scalarFall s bs)
    unfold scalarFall scalarFall.match_1
    dsimp only
    repeat' first | (apply consOk P <;> intros) | (apply nilOk P <;> first | (intro t h; cases h; exact Nat.le_refl _) | (intro _ t h; cases h)) | (apply condOk P <;> intro <;> subst_vars) | (intro t h; cases h)
  unfold step at h; dsimp only at h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h
  · split at h <;> try cases h
    split at h <;> try cases h
    unfold call at h; split at h <;> cases h; simp
  · cases h; exact Nat.le_refl _
  · cases h; exact Nat.le_refl _
  · contradiction
  · split at h
    · exact sc _ _ h
    · split at h <;> first | (unfold saveCount at h; cases h; simp) | (cases h <;> exact Nat.le_refl _)

theorem path_log (a : Path e linked s xs t) : s.log.length ≤ t.log.length := by
  induction a with
  | refl => exact Nat.le_refl _
  | snoc _ h ih => exact Nat.le_trans ih (logs_grow h)

def FailureSite (e : RuntimeEnv) (s : State) : Prop :=
  ∀ xs t k u, Path e linked s xs t → step e linked t = .failed k u →
    t.pc = 57 ∧ e.invoke lean_nat_big_sub t = .error k ∧
    u = {t with log := t.log ++ [.failed lean_nat_big_sub [t.r 7,3] k]}

theorem failure_of_site
    (site : ∀ e d frame n s, RuntimeLaws e d → Initial d frame n s → FailureSite e s)
    (sub : ∀ e t, t.pc = 57 → step e linked t = call e lean_nat_big_sub t) : FailureProp := by
  intro e d frame n s laws init
  have fail := site e d frame n s laws init
  constructor
  · constructor
    · intro h
      unfold AdequateAlloc at h
      apply Classical.byContradiction
      intro no
      apply h
      rintro t ⟨xs,path⟩ pc
      cases he : e.invoke lean_nat_big_sub t with
      | ok r => exact ⟨r,rfl⟩
      | error k =>
        exfalso; apply no
        refine ⟨xs ++ [t.pc],k,{t with log := t.log ++ [.failed lean_nat_big_sub (args lean_nat_big_sub t) k]},xs,t,path,rfl,?_⟩
        rw [sub e t pc,call,he]
    · rintro ⟨_,k,u,xs,t,path,_,h⟩ alloc
      obtain ⟨pc,err,_⟩ := fail xs t k u path h
      obtain ⟨r,ok⟩ := alloc t ⟨xs,path⟩ pc
      rw [ok] at err; contradiction
  · intro xs t k u path h
    obtain ⟨pc,err,eq⟩ := fail xs t k u path h
    refine ⟨pc,err,eq,?_,id⟩
    intro hl
    unfold StockAllowed PrivateReversible at hl
    rw [eq] at hl
    have grow := path_log path
    have len : (t.log ++ [Event.failed lean_nat_big_sub [t.r 7,3] k]).length = s.log.length :=
      congrArg List.length hl
    simp only [List.length_append, List.length_cons, List.length_nil] at len
    omega
#print axioms failure_of_site

theorem call_decoded (i : Image) (e : RuntimeEnv) (s : State) (f : Sym) (v q : Nat)
    (hd : dead s.pc = false) (hv : listing.lookup s.pc = some v)
    (hb : slice i.text s.pc (width v) = be (width v) v)
    (hy : decodeEdge i.text s.pc = .call q (s.pc+5))
    (hr : resolve i s.pc = some f) (h : sites.lookup s.pc = some f) :
    step e i s = call e f s := by
  unfold step
  simp only [hd,hv,hb,hy,ne_eq,not_true_eq_false,false_and,Bool.false_eq_true,ite_false]
  rw [hr]
  simp only [h,ite_true]

theorem sub_step (e : RuntimeEnv) (s : State) (h : s.pc = 57) : step e linked s = call e lean_nat_big_sub s := by
  apply call_decoded linked e s _ 0xe802020000 576 <;> rw [h] <;> decide +kernel

theorem consSafe (b : Bytes) (f : Nat → Bytes → StepOutcome) (g : Nat.hasNotBit 2 b.ctorIdx → StepOutcome)
    (k : Failure) (u : State) (a : ∀ x xs, f x xs ≠ .failed k u) (c : ∀ h, g h ≠ .failed k u) :
    got._sparseCasesOn_1 (motive := fun _ => StepOutcome) b f g ≠ .failed k u := by
  cases b with
  | nil => exact c (by unfold Nat.hasNotBit; decide)
  | cons x xs => exact a x xs
theorem nilSafe (b : Bytes) (f : StepOutcome) (g : Nat.hasNotBit 1 b.ctorIdx → StepOutcome)
    (k : Failure) (u : State) (a : f ≠ .failed k u) (c : ∀ h, g h ≠ .failed k u) :
    got._sparseCasesOn_2 (motive := fun _ => StepOutcome) b f g ≠ .failed k u := by
  cases b with
  | nil => exact a
  | cons x xs => exact c (by change Nat.hasNotBit 1 1; unfold Nat.hasNotBit; decide)
theorem condSafe (p : Prop) [Decidable p] (f : p → StepOutcome) (g : ¬p → StepOutcome)
    (k : Failure) (u : State) (a : ∀ h, f h ≠ .failed k u) (c : ∀ h, g h ≠ .failed k u) :
    dite p f g ≠ .failed k u := by split <;> first | apply a | apply c
theorem scalar_no_fail : ∀ (s : State) (bs : Bytes) (k : Failure) (u : State), scalarFall s bs ≠ .failed k u := by
  intro s bs k u
  unfold scalarFall scalarFall.match_1
  dsimp only
  repeat' first | (apply consSafe <;> intros) | (apply nilSafe <;> intro h <;> first | cases h | (intro z; cases z)) | (apply condSafe <;> intro <;> subst_vars) | (intro h; cases h)

theorem site_failed (e : RuntimeEnv) (i : Image) (t u : State) (k : Failure)
    (h : step e i t = .failed k u) : ∃ f, sites.lookup t.pc = some f ∧ call e f t = .failed k u := by
  unfold step at h
  dsimp only at h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> try cases h
  · split at h <;> try cases h
    split at h <;> try cases h
    exact ⟨_,by assumption,h⟩
  · split at h
    · exact False.elim (scalar_no_fail _ _ _ _ h)
    · split at h <;> cases h

theorem failure_of_progress (pr : ProgressProp) : FailureProp := by
  apply failure_of_site _ sub_step
  intro e d frame n s laws init xs t k u path h
  obtain ⟨f,hf,cf⟩ := site_failed e linked t u k h
  obtain ⟨_,c,perm,_⟩ := (pr e d frame n s laws init t ⟨xs,path⟩).2.2.2.2.1 f hf
  have success := (laws f t c perm).2
  unfold call at cf
  cases he : e.invoke f t with
  | ok r => rw [he] at cf; contradiction
  | error err =>
    rw [he] at cf success
    change f = lean_nat_big_sub at success
    subst f
    cases cf
    obtain ⟨pc,_,r6⟩ := perm.2.2.1
    exact ⟨pc,he,by simp [args,r6]⟩
#print axioms scalar_no_fail
#print axioms failure_of_progress
end Joined61

-- Memory and ownership
namespace Joined61
open Sym
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {d : World} {m m' : Mem} {h h' frame : Store} {p q : W} {c : Cell}

theorem read_eq {a k : Nat} (eq : ∀ i, inside a k i → m' i = m i) : read m' a k = read m a k := by
  unfold read
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [eq _ (by have := List.mem_range.mp hi; unfold inside; omega)]

theorem write_out {a k v i : Nat} (no : ¬inside a k i) : write m a k v i = m i := ite_eq_right no
theorem write_rw {a k v i : Nat} (b : rwByte (m i)) : rwByte (write m a k v i) := by
  unfold write; split <;> exact b

theorem le_cons (a : Nat) (xs : Bytes) : le (a::xs) = a + 256*le xs := rfl
theorem read_succ (m : Mem) (p k : Nat) : read m p (k+1) = (m p).val.toNat + 256*read m (p+1) k := by
  simp only [read,List.range_succ_eq_map,List.map_cons,List.map_map,le_cons,Nat.add_zero,Function.comp_def]
  congr 4
  funext x
  rw [show p+x.succ = p+1+x by omega]

theorem read_write (m : Mem) (a k v : Nat) (hv : v < 256^k) : read (write m a k v) a k = v := by
  suffices ∀ j n, j+n = k → read (write m a k v) (a+j) n = v / 256^j from this 0 k (by omega) |>.trans (by simp)
  intro j n
  induction n generalizing j with
  | zero =>
    intro eq
    rw [Nat.div_eq_of_lt (by simpa [← eq] using hv : v < 256^j)]
    rfl
  | succ n ih =>
    intro eq
    rw [read_succ, Nat.add_assoc, ih (j+1) (by omega),Nat.pow_succ,← Nat.div_div_eq_div_mul]
    have a1 : a ≤ a+j ∧ a+j < a+k := by omega
    simp only [write,ite_eq_left a1,Nat.add_sub_cancel_left,BitVec.toNat_ofNat]
    exact Nat.mod_add_div _ 256

def SubCells (h' h : Store) : Prop := ∀ p c, h' p = some c → ∃ b, h p = some b ∧ b.size = c.size
theorem release_sub (h : Store) (p : W) : SubCells (release h p) h := by
  intro q c hc
  unfold release at hc
  cases he : h p with
  | none => rw [he] at hc; exact ⟨_,hc,rfl⟩
  | some b =>
    rw [he] at hc
    by_cases eq : q = p
    · subst q; simp only [put,ite_true] at hc
      split at hc <;> cases hc
      exact ⟨b,he,rfl⟩
    · exact ⟨c,by simpa [put,eq] using hc,rfl⟩

theorem inv_update (mi : MemoryInv d m h) (sub : SubCells h' h)
    (tx : ∀ i, text d i → m' i = m i) (rw' : ∀ i, rwByte (m i) → rwByte (m' i))
    (data : ∀ p b, h' p = some b → B ≤ b.value ∧ 1 ≤ b.rc ∧ b.rc < 2^31 ∧
      (header m' p).toNat = b.rc ∧ read m' (p.toNat+8) (b.size-8) = b.value) : MemoryInv d m' h' := by
  obtain ⟨a,b,c0,d0,t,s,heap⟩ := mi
  refine ⟨a,b,c0,d0,?_,?_,?_⟩
  · intro i hi; rw [tx _ (by unfold text inside; omega)]; exact t i hi
  · intro i hi; exact ⟨rw' i (s i hi).1,(s i hi).2⟩
  intro p v hv
  obtain ⟨u,hu,sz⟩ := sub _ _ hv
  obtain ⟨pn,al,low,mul,bnd,_,_,_,_,_,ext⟩ := heap _ _ hu
  obtain ⟨big,lo,up,hdr,rd⟩ := data _ _ hv
  rw [sz] at low mul bnd
  refine ⟨pn,al,low,mul,bnd,big,lo,up,hdr,rd,?_⟩
  intro i hi
  obtain ⟨r,no,nt,nc,dis⟩ := ext i (by unfold extent; rw [sz]; exact hi)
  refine ⟨rw' i r,no,nt,nc,?_⟩
  intro q f hf ne
  obtain ⟨g,hg,eq⟩ := sub _ _ hf
  unfold extent; rw [← eq]; exact dis _ _ hg ne

theorem inv_stack (mi : MemoryInv d m h) (a v : Nat) (st : ∀ i, inside a 8 i → stack d i) :
    MemoryInv d (write m a 8 v) h := by
  apply inv_update mi (fun _ _ hp => ⟨_,hp,rfl⟩) _ (fun _ => write_rw)
  · intro p b hb
    obtain ⟨_,_,sz,_,_,big,lo,up,hdr,rd,ext⟩ := mi.2.2.2.2.2.2 _ _ hb
    have eq : ∀ i, extent p b i → write m a 8 v i = m i := fun i hi => write_out fun ha => (ext i hi).2.1 (st i ha)
    refine ⟨big,lo,up,?_,?_⟩
    · unfold header; rw [read_eq (m := m) (fun i hi => eq i (by unfold extent inside; unfold inside at hi; omega))]; exact hdr
    · rw [read_eq (m := m) (fun i hi => eq i (by unfold extent inside; unfold inside at hi; omega))]; exact rd
  · intro i hi; exact write_out fun ha => (mi.2.2.2.2.2.1 i (st i ha)).2.1 hi

theorem inv_release (mi : MemoryInv d m h) (hp : h p = some c) :
    MemoryInv d (if c.rc = 1 then m else write m p.toNat 4 (c.rc-1)) (release h p) := by
  obtain ⟨_,_,sz,_,_,_,_,up,_,_,ext⟩ := mi.2.2.2.2.2.2 _ _ hp
  have area : ∀ i, inside p.toNat 4 i → extent p c i := by unfold extent inside; omega
  apply inv_update mi (release_sub h p)
  · intro i hi; split
    · rfl
    exact write_out fun ha => (ext i (area i ha)).2.2.1 hi
  · intro i hr; split; exact hr; exact write_rw hr
  intro q b hb
  rw [release,hp] at hb
  by_cases eq : q = p
  · subst q
    simp only [put,ite_true] at hb
    split at hb
    · contradiction
    next ne =>
      cases hb
      obtain ⟨_,_,_,_,_,big,lo,_,_,rd,_⟩ := mi.2.2.2.2.2.2 _ _ hp
      rw [ite_eq_right ne]
      refine ⟨big,by dsimp; omega,by dsimp; omega,?_,?_⟩
      · unfold header; rw [read_write _ _ _ _ (by omega),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      · rw [read_eq (m := m) (fun i hi => write_out (by unfold inside at *; omega))]; exact rd
  · have hq : h q = some b := by simpa [put,eq] using hb
    obtain ⟨_,_,size,_,_,big,lo,hi,hdr,rd,_⟩ := mi.2.2.2.2.2.2 _ _ hq
    refine ⟨big,lo,hi,?_⟩
    split
    · exact ⟨hdr,rd⟩
    have same : ∀ i, extent q b i → write m p.toNat 4 (c.rc-1) i = m i := fun i he =>
      write_out fun ha => (ext i (area i ha)).2.2.2.2 q b hq eq he
    constructor
    · unfold header; rw [read_eq (m := m) (fun i h0 => same i (by unfold extent inside; unfold inside at h0; omega))]; exact hdr
    · rw [read_eq (m := m) (fun i h0 => same i (by unfold extent inside; unfold inside at h0; omega))]; exact rd
#print axioms inv_release
end Joined61

-- Safe execution segments and terminal paths
namespace Joined61
open Sym
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {d : World} {e : RuntimeEnv} {s t u o : State} {xs ys : List Nat} {frame : Store}

def Safe (e : RuntimeEnv) (d : World) (o t : State) : Prop :=
  MemoryInv d t.mem t.heap ∧ dead t.pc = false ∧
  (t.pc = 109 → t.flag = false ∧ ∃ u, step e linked t = .more u ∧ u.pc = 111) ∧
  (t.pc = 47 → t.flag = true ∧ ∃ u, step e linked t = .more u ∧ u.pc = 49) ∧
  (∀ f, sites.lookup t.pc = some f → SavedFrame d o t ∧ ∃ c, Permitted d f t c ∧ CallStepRel e t (step e linked t)) ∧
  ((∃ u, step e linked t = .more u) ∨ (∃ u ra, step e linked t = .returned u ra) ∨ (∃ k u, step e linked t = .failed k u))

def Seg (e : RuntimeEnv) (d : World) (o s : State) (xs : List Nat) (t : State) : Prop :=
  Path e linked s xs t ∧ ∀ ys u, Path e linked s ys u → ys.length < xs.length → Safe e d o u

theorem Seg.cat (a : Seg e d o s xs t) (b : Seg e d o t ys u) : Seg e d o s (xs++ys) u := by
  refine ⟨a.1.cat b.1,?_⟩
  intro zs v pv lt
  by_cases le : zs.length < xs.length
  · exact a.2 _ _ pv le
  have cut : ∀ {s t v : State} {xs zs : List Nat}, Path e linked s xs t → Path e linked s zs v → xs.length ≤ zs.length →
      ∃ ws, Path e linked t ws v ∧ ws.length + xs.length = zs.length := by
    intro s t v xs
    induction xs generalizing s with
    | nil => intro zs p q _; obtain rfl := p.empty; exact ⟨_,q,rfl⟩
    | cons x xs ih =>
      intro zs p q h
      cases zs with
      | nil => simp at h
      | cons z zs =>
        obtain ⟨_,r,hr,pr⟩ := p.front
        obtain ⟨_,w,hw,pw⟩ := q.front
        obtain rfl := StepOutcome.more.inj (hr.symm.trans hw)
        obtain ⟨ws,pv,eq⟩ := ih pr pw (by simpa using h)
        exact ⟨_,pv,by simp [← eq,Nat.add_assoc]⟩
  obtain ⟨ws,path,eq⟩ := cut a.1 pv (by omega)
  rw [List.length_append] at lt
  exact b.2 _ _ path (by omega)

theorem one (h : step e linked s = .more t) (a : Safe e d o s) : Seg e d o s [s.pc] t := by
  refine ⟨Path.refl.snoc h,?_⟩
  intro ys u p lt
  cases ys with
  | nil => obtain rfl := p.empty; exact a
  | cons => simp at lt

def Plain (p : Nat) := dead p = false ∧ p ≠ 109 ∧ p ≠ 47 ∧ sites.lookup p = none
theorem plain (mi : MemoryInv d s.mem s.heap) (h : step e linked s = .more t) (a : Plain s.pc) : Seg e d o s [s.pc] t := by
  refine one h ⟨mi,a.1,fun p => False.elim (a.2.1 p),fun p => False.elim (a.2.2.1 p),?_,.inl ⟨_,h⟩⟩
  intro f hf; rw [a.2.2.2] at hf; contradiction

def SameMH (s : State) (z : StepOutcome) : Prop := ∀ t, z = .more t → t.mem = s.mem ∧ t.heap = s.heap
theorem scalar_mh (s : State) (bs : Bytes) : SameMH s (scalarFall s bs) := by
  unfold scalarFall scalarFall.match_1
  dsimp only
  repeat' first | (apply consOk (SameMH s) <;> intros) | (apply nilOk (SameMH s) <;> first | (intro t h; cases h; exact ⟨rfl,rfl⟩) | (intro _ t h; cases h)) | (apply condOk (SameMH s) <;> intro <;> subst_vars) | (intro t h; cases h)

def TailPC (p : Nat) := 121 ≤ p ∧ p ≠ 134 ∧ dead p = false
theorem tail_mem (e : RuntimeEnv) (i : Image) (s t : State) (p : 121 ≤ s.pc)
    (h : step e i s = .more t) : t.mem = s.mem ∧ t.heap = s.heap := by
  have no : sites.lookup s.pc = none := by
    cases hq : sites.lookup s.pc with
    | none => rfl
    | some f => have a := lookup_mem hq; simp [sites] at a; grind
  unfold step at h
  dsimp only at h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h
  · simp [no] at h; split at h <;> contradiction
  · cases h; exact ⟨rfl,rfl⟩
  · cases h; exact ⟨rfl,rfl⟩
  · contradiction
  · split at h
    · exact scalar_mh s _ t h
    · split at h <;> first | omega | (cases h <;> exact ⟨rfl,rfl⟩)

def TailList (xs : List Nat) := ∀ p ∈ xs, 121 ≤ p
theorem tail_seg (mi : MemoryInv d s.mem s.heap) (a : Path e linked s xs t) (b : TailList xs) : Seg e d o s xs t := by
  induction xs generalizing s with
  | nil => exact ⟨a,by simp⟩
  | cons p xs ih =>
    obtain ⟨rfl,v,h,g⟩ := a.front
    have ge := b _ (by simp : s.pc ∈ s.pc::xs)
    obtain ⟨m,hp⟩ := tail_mem _ _ _ _ ge h
    have pn : Plain s.pc := by
      refine ⟨?_,by omega,by omega,?_⟩
      · cases q : dead s.pc with
        | false => rfl
        | true => rw [unsupported_proved _ _ _ q] at h; contradiction
      · cases q : sites.lookup s.pc with
        | none => rfl
        | some f => have hq := lookup_mem q; simp [sites] at hq; grind
    exact (plain mi h pn).cat (ih (by rw [m,hp]; exact mi) g (fun i hi => b i (by simp [hi])))

theorem body_tail (n : Nat) : TailList (bodyPCs n) := by
  have rep (k : Nat) (xs : List Nat) (a : TailList xs) : TailList (List.replicate k xs).flatten := by
    intro p hp
    obtain ⟨l,hl,hpl⟩ := List.mem_flatten.mp hp
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hl
    exact a _ hpl
  have r := rep (n%4) remainderPCs (by unfold TailList remainderPCs; decide)
  have q := rep (n/4) quadPCs (by unfold TailList quadPCs; decide)
  unfold TailList at *
  unfold bodyPCs
  split <;> split <;> simp only [List.mem_append,List.mem_cons,List.not_mem_nil] <;> grind (branches := 40)

theorem tag_tail (n : Nat) : TailList (taggedPCs n) := by
  have h := body_tail n
  unfold TailList at *
  unfold taggedPCs
  split <;> simp only [List.mem_append,List.mem_cons,List.not_mem_nil] <;> grind

def Done (e : RuntimeEnv) (d : World) (o s : State) (xs : List Nat) (out : StepOutcome) :=
  ∃ ys u, Seg e d o s ys u ∧ xs = ys ++ [u.pc] ∧ Safe e d o u ∧ step e linked u = out ∧ Terminal out
theorem Done.ends {out : StepOutcome} (a : Done e d o s xs out) : Ends e s xs out := by
  obtain ⟨ys,u,b,c,_,g,_⟩ := a; exact ⟨ys,u,b.1,c,g⟩
theorem Done.safe {out : StepOutcome} (a : Done e d o s xs out) (r : Reaches e s t) : Safe e d o t := by
  obtain ⟨ys,u,b,_,c,g,k⟩ := a
  obtain ⟨zs,pr⟩ := r
  obtain ⟨ws,eq,p⟩ := deterministic b.1 g k pr
  cases ws with
  | nil => obtain rfl := p.empty; exact c
  | cons => exact b.2 _ _ pr (by rw [eq]; simp)
theorem ret_done {ra : W} (mi : MemoryInv d s.mem s.heap) (a : Ends e s returnPCs (.returned t ra)) :
    Done e d o s returnPCs (.returned t ra) := by
  obtain ⟨ys,v,h,eq,g⟩ := a
  have tl : TailList ys := by
    intro p hp
    exact (show TailList returnPCs by unfold TailList returnPCs; decide) p (by rw [eq]; simp [hp])
  have pc : v.pc = 361 := by
    have e1 := congrArg List.getLast? eq
    simpa [returnPCs] using e1.symm
  have inv : MemoryInv d v.mem v.heap := by
    clear eq g pc
    induction h with
    | refl => exact mi
    | @snoc ys u v _ h ih =>
      obtain ⟨m,k⟩ := tail_mem _ _ _ _ (tl u.pc (by simp)) h
      rw [m,k]; exact ih (fun i hi => tl i (by simp [hi]))
  refine ⟨ys,v,tail_seg mi h tl,eq,⟨inv,by rw [pc]; decide,by omega,by omega,?_,.inr (.inl ⟨_,_,g⟩)⟩,g,by intro; simp⟩
  intro f hf; rw [pc,show sites.lookup 361 = none by decide] at hf; contradiction
#print axioms tail_seg
end Joined61

-- Decoded entry and heap instructions
namespace Joined61
open Sym
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
macro "early" name:ident p:num v:num q:num "=>" out:term : command =>
  `(theorem $name (e : RuntimeEnv) (s : State) (h : s.pc = $p) : step e linked s = ($out s) := by
    unfold step
    simp only [h, show dead $p = false by decide, Bool.false_eq_true, ite_false,
      show listing.lookup $p = some $v by decide +kernel,
      show slice linked.text $p (width $v) = be (width $v) $v by decide +kernel,
      ne_eq, not_true_eq_false, false_and, show decodeEdge linked.text $p = .fall $q by decide +kernel,
      show ¬182 ≤ $p by decide, advance, show next $p = $q by decide +kernel])
macro "earlyMov" name:ident p:num v:num q:num j:num x:term : command =>
  `(early $name $p $v $q => (fun s : State => StepOutcome.more {s with pc := $q, r := setReg s.r $j ($x s)}))
macro "earlyTest" name:ident p:num v:num q:num x:term : command =>
  `(early $name $p $v $q => (fun s : State => StepOutcome.more {s with pc := $q, flag := $x s}))
macro "pushPc" name:ident p:num v:num q:num j:num : command =>
  `(theorem $name (e : RuntimeEnv) (s : State) (h : s.pc = $p) :
      step e linked s = .more {s with pc := $q, r := setReg s.r 4 (s.r 4-8), mem := write s.mem (s.r 4-8).toNat 8 (s.r $j).toNat} := by
    unfold step
    simp only [h, show dead $p = false by decide, Bool.false_eq_true, ite_false,
      show listing.lookup $p = some $v by decide +kernel,
      show slice linked.text $p (width $v) = be (width $v) $v by decide +kernel,
      ne_eq, not_true_eq_false, false_and, show decodeEdge linked.text $p = .fall $q by decide +kernel,
      show ¬182 ≤ $p by decide, push, advance, show next $p = $q by decide +kernel])
pushPc s0 0 0x4157 2 15
pushPc s2 2 0x4156 4 14
pushPc s4 4 0x53 5 3
earlyMov s5 5 0x4889f3 8 3 (fun s : State => s.r 6)
earlyMov s8 8 0x4989fe 11 14 (fun s : State => s.r 7)
earlyTest s11 11 0x41f6c601 15 (fun s : State => (s.r 14 &&& 1) == 0)
forkPc s15 15 0x7568 117 121 17
early s17 17 0x6666666666662e0f1f840000000000 32 => (fun s : State => StepOutcome.more {s with pc := 32})
earlyMov s32 32 0xbe01000000 37 6 (fun _ : State => 1)
earlyMov s37 37 0x4c89f7 40 7 (fun s : State => s.r 14)
earlyTest s45 45 0x84c0 47 (fun s : State => (s.r 0).toNat % 256 == 0)
forkPc s47 47 0x7555 117 134 49
earlyMov s49 49 0xbe03000000 54 6 (fun _ : State => 3)
earlyMov s54 54 0x4c89f7 57 7 (fun s : State => s.r 14)
earlyMov s62 62 0x4989c7 65 15 (fun s : State => s.r 0)
earlyMov s65 65 0x418b06 68 0 (fun s : State => w (header s.mem (s.r 14)).toNat)
earlyTest s68 68 0x83f802 71 (fun s : State => decide (((s.r 0).truncate 32).toInt < 2))
forkPc s71 71 0x7c22 124 107 73
earlyMov s73 73 0xffc8 75 0 (fun s : State => w (((s.r 0).truncate 32)-1).toNat)
early s75 75 0x418906 78 => (fun s : State => saveCount s false)
earlyTest s78 78 0x41f6c701 82 (fun s : State => (s.r 15 &&& 1) == 0)
forkPc s82 82 0x7548 117 156 84
earlyMov s84 84 0x4c89ff 87 7 (fun s : State => s.r 15)
earlyMov s92 92 0x4801d8 95 0 (fun s : State => s.r 0+s.r 3)
earlyMov s95 95 0x48c1e005 99 0 (fun s : State => s.r 0 <<< 5)
earlyMov s99 99 0x4831c3 102 3 (fun s : State => s.r 3 ^^^ s.r 0)
earlyMov s102 102 0x4d89fe 105 14 (fun s : State => s.r 15)
control s105 105 0xebb5 (.jump 32) 235 => (fun s : State => StepOutcome.more {s with pc := 32})
earlyTest s107 107 0x85c0 109 (fun s : State => (s.r 0).toNat % 2^32 == 0)
forkPc s109 109 0x74df 116 78 111
earlyMov s111 111 0x4c89f7 114 7 (fun s : State => s.r 14)
control s119 119 0xebd5 (.jump 78) 235 => (fun s : State => StepOutcome.more {s with pc := 78})
earlyMov s156 156 0x49d1ef 159 15 (fun s : State => s.r 15 >>> 1)
earlyMov s159 159 0x498d041f 163 0 (fun s : State => s.r 15+s.r 3)
earlyMov s163 163 0x48c1e005 167 0 (fun s : State => s.r 0 <<< 5)
earlyMov s167 167 0x4831c3 170 3 (fun s : State => s.r 3 ^^^ s.r 0)
earlyMov s170 170 0x4d89fe 173 14 (fun s : State => s.r 15)
earlyTest s173 173 0x4d85f6 176 (fun s : State => s.r 14 == 0)
forkPc s176 176 0x0f84ab000000 15 353 182

theorem call_dec {e : RuntimeEnv} {s : State} {f : Sym} (h : sites.lookup s.pc = some f) :
    step e linked s = call e f s := by
  have hm := lookup_mem h
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨p,rfl⟩ | ⟨p,rfl⟩ | ⟨p,rfl⟩ | ⟨p,rfl⟩
  · apply call_decoded linked e s _ 0xe803020000 560 <;> rw [p] <;> decide +kernel
  · exact sub_step e s p
  · apply call_decoded linked e s _ 0xe8f4010000 592 <;> rw [p] <;> decide +kernel
  · apply call_decoded linked e s _ 0xe889010000 512 <;> rw [p] <;> decide +kernel
end Joined61

-- Stack and caller preservation
namespace Joined61
open Sym
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {d : World} {e : RuntimeEnv} {s t u o : State} {xs ys : List Nat} {frame : Store} {n : Nat}

structure Base (d : World) (frame : Store) (o t : State) : Prop where
  mi : MemoryInv d t.mem t.heap
  sf : SavedFrame d o t
  r5 : t.r 5 = o.r 5
  r12 : t.r 12 = o.r 12
  r13 : t.r 13 = o.r 13
  caller : ∀ a, d.caller a → t.mem a = o.mem a
  bytes : ∀ p c, frame p = some c → ∀ a, extent p c a → ¬ (p = o.r 7 ∧ inside p.toNat 4 a) → t.mem a = o.mem a

theorem Base.same (b : Base d frame o s) (m : t.mem = s.mem) (h : t.heap = s.heap)
    (r4 : t.r 4 = s.r 4) (r5 : t.r 5 = s.r 5) (r12 : t.r 12 = s.r 12) (r13 : t.r 13 = s.r 13) : Base d frame o t := by
  exact ⟨by rw [m,h]; exact b.mi,by unfold SavedFrame; rw [m,r4]; exact b.sf,r5.trans b.r5,r12.trans b.r12,r13.trans b.r13,
    by rw [m]; exact b.caller,by rw [m]; exact b.bytes⟩

theorem Base.move (b : Base d frame o s) (mi : MemoryInv d t.mem t.heap)
    (r4 : t.r 4 = s.r 4) (r5 : t.r 5 = s.r 5) (r12 : t.r 12 = s.r 12) (r13 : t.r 13 = s.r 13)
    (st : ∀ a, stack d a → t.mem a = s.mem a) (ca : ∀ a, d.caller a → t.mem a = s.mem a)
    (fr : ∀ p c, frame p = some c → ∀ a, extent p c a → ¬ (p = o.r 7 ∧ inside p.toNat 4 a) → t.mem a = s.mem a) :
    Base d frame o t := by
  refine ⟨mi,?_,r5.trans b.r5,r12.trans b.r12,r13.trans b.r13,fun a h => (ca a h).trans (b.caller a h),
    fun p c h a he no => (fr p c h a he no).trans (b.bytes p c h a he no)⟩
  have sp := mi.2.1
  have eq (a : Nat) (lo : d.sp-24 ≤ a) (hi : a ≤ d.sp) : read t.mem a 8 = read s.mem a 8 :=
    read_eq fun i h => st i (by unfold stack inside; unfold inside at h; omega)
  unfold SavedFrame
  rw [r4,eq _ (by omega) (by omega),eq (d.sp-16) (by omega) (by omega),eq (d.sp-8) (by omega) (by omega),eq d.sp (by omega) (by omega)]
  exact b.sf

theorem tagbit (n : Nat) (_hn : n < B) : ((box n &&& 1) == 0) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have eq := congrArg BitVec.toNat (beq_iff_eq.mp h)
  rw [BitVec.toNat_and] at eq
  change (box n).toNat &&& (2^1-1) = 0 at eq
  rw [Nat.and_two_pow_sub_one_eq_mod] at eq
  change (2*n+1)%2^64 % 2 = 0 at eq
  omega
theorem evenbit (p : W) (hp : p.toNat % 8 = 0) : ((p &&& 1) == 0) = true := by
  apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change p.toNat &&& (2^1-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]; omega

def pro : List Nat := [0,2,4,5,8,11,15]
theorem entry (e : RuntimeEnv) (init : Initial d frame n o) :
    ∃ t, Seg e d o o pro t ∧ Base d frame o t ∧ t.pc = (if n < B then 121 else 17) ∧
      t.r 14 = o.r 7 ∧ t.r 3 = o.r 6 ∧ t.heap = o.heap ∧ t.log = [] := by
  obtain ⟨pc,log,sp,mi,own⟩ := init
  have lo := mi.2.1
  have hi := mi.2.2.1
  unfold limit at hi
  let x := o.r 4
  have a8 : (x-8).toNat = d.sp-8 := by rw [BitVec.toNat_sub]; change (2^64-8+x.toNat)%2^64 = _; dsimp [x]; omega
  have a16 : (x-8-8).toNat = d.sp-16 := by rw [BitVec.toNat_sub,a8]; change (2^64-8+(d.sp-8))%2^64 = _; omega
  have a24 : (x-8-8-8).toNat = d.sp-24 := by rw [BitVec.toNat_sub,a16]; change (2^64-8+(d.sp-16))%2^64 = _; omega
  have i1 := inv_stack mi (x-8).toNat (o.r 15).toNat (by unfold stack inside; omega)
  have i2 := inv_stack i1 (x-8-8).toNat (o.r 14).toNat (by unfold stack inside; omega)
  have i3 := inv_stack i2 (x-8-8-8).toNat (o.r 3).toNat (by unfold stack inside; omega)
  have a := plain (o := o) mi (s0 e o pc) (by rw [pc]; unfold Plain; decide)
  have b := a.cat (plain i1 (s2 e _ rfl) (by exact (show Plain 2 by unfold Plain; decide)))
  have c := b.cat (plain i2 (s4 e _ rfl) (show Plain 4 by unfold Plain; decide))
  have f := c.cat (plain i3 (s5 e _ rfl) (show Plain 5 by unfold Plain; decide))
  have g := f.cat (plain i3 (s8 e _ rfl) (show Plain 8 by unfold Plain; decide))
  have j := g.cat (plain i3 (s11 e _ rfl) (show Plain 11 by unfold Plain; decide))
  have k := j.cat (plain i3 (s15 e _ rfl) (show Plain 15 by unfold Plain; decide))
  rw [pc] at k
  have sub : SubCells frame o.heap := by
    unfold Own at own; split at own
    · rw [own.2]; exact fun _ _ h => ⟨_,h,rfl⟩
    · rw [← own.2]; exact release_sub _ _
  let mm := write (write (write o.mem (x-8).toNat 8 (o.r 15).toNat) (x-8-8).toNat 8 (o.r 14).toNat) (x-8-8-8).toNat 8 (o.r 3).toNat
  have out (i : Nat) (no : ¬stack d i) : mm i = o.mem i := by
    unfold stack inside at no
    unfold mm
    rw [write_out (by unfold inside; omega),write_out (by unfold inside; omega),write_out (by unfold inside; omega)]
  refine ⟨_,k,⟨i3,?_,rfl,rfl,rfl,?_,?_⟩,?_,rfl,rfl,rfl,log⟩
  · refine ⟨a24,?_,?_,?_,?_⟩
    · change read mm (d.sp-24) 8 = _; rw [← a24]; exact read_write _ _ _ _ (o.r 3).isLt
    · change read mm (d.sp-16) 8 = _; unfold mm
      rw [read_eq (m := write (write o.mem (x-8).toNat 8 (o.r 15).toNat) (x-8-8).toNat 8 (o.r 14).toNat) (fun i h => write_out (by unfold inside at *; omega)),← a16]
      exact read_write _ _ _ _ (o.r 14).isLt
    · change read mm (d.sp-8) 8 = _
      have eq : ∀ i, inside (d.sp-8) 8 i → mm i = write o.mem (x-8).toNat 8 (o.r 15).toNat i := by
        intro i he; unfold mm; unfold inside at he
        rw [write_out (by unfold inside; omega),write_out (by unfold inside; omega)]
      rw [read_eq eq,← a8]; exact read_write _ _ _ _ (o.r 15).isLt
    · change read mm d.sp 8 = _
      apply read_eq; intro i he; unfold mm; unfold inside at he
      rw [write_out (by unfold inside; omega),write_out (by unfold inside; omega),write_out (by unfold inside; omega)]
  · exact fun i hi => out i fun st => (mi.2.2.2.2.2.1 i st).2.2 hi
  · intro p v hv i he _
    obtain ⟨w,hw,sz⟩ := sub _ _ hv
    exact out i ((mi.2.2.2.2.2.2 p w hw).2.2.2.2.2.2.2.2.2.2 i (by unfold extent; rw [sz]; exact he)).2.1
  · change (if (!((o.r 7 &&& 1) == 0)) then 121 else 17) = _
    unfold Own at own; split at own
    next lt => rw [own.1,tagbit n lt,ite_eq_left lt]; rfl
    next ge =>
      obtain ⟨⟨v,hv,_⟩,_⟩ := own
      rw [evenbit _ (mi.2.2.2.2.2.2 _ _ hv).2.1,ite_eq_right ge]; rfl
end Joined61

-- Return, tagged execution, and equality call
namespace Joined61
open Sym
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {d : World} {e : RuntimeEnv} {s t u o : State} {xs ys : List Nat} {frame : Store} {n : Nat}

def Success (e : RuntimeEnv) (d : World) (frame : Store) (n : Nat) (o : State) :=
  ∃ xs t ra, Done e d o o xs (.returned t ra) ∧ Post e d frame n o xs t ra

theorem close_run (b : Base d frame o s) (a : Seg e d o o xs s) (p : s.pc = 353)
    (v : s.r 3 = countdown n (o.r 6)) (h : s.heap = frame) (l : s.log = T n (context e o))
    (r : Routes n (context e o).count (xs ++ returnPCs)) : Success e d frame n o := by
  obtain ⟨t,ra,fin,pc,val,hp,m,lg,sp,ret,r3,r14,r15,r5,r12,r13⟩ := finish e s p
  obtain ⟨st,k3,k14,k15,ra0⟩ := b.sf
  have lo := b.mi.2.1
  have hi := b.mi.2.2.1
  unfold limit at hi
  have a8 : (s.r 4+8).toNat = d.sp-16 := by rw [BitVec.toNat_add,st]; change (d.sp-24+8)%2^64 = _; omega
  have a16 : (s.r 4+16).toNat = d.sp-8 := by rw [BitVec.toNat_add,st]; change (d.sp-24+16)%2^64 = _; omega
  have a24 : (s.r 4+24).toNat = d.sp := by rw [BitVec.toNat_add,st]; change (d.sp-24+24)%2^64 = _; omega
  have dn : Done e d o o (xs ++ returnPCs) (.returned t ra) := by
    obtain ⟨dz,du,dh,dc,ds,dg,dk⟩ := ret_done b.mi fin
    refine ⟨_,du,a.cat dh,?_,ds,dg,dk⟩
    rw [dc]; exact (List.append_assoc ..).symm
  refine ⟨_,t,ra,dn,pc,val.trans v,?_,?_,?_,hp.trans h,?_,?_,?_,lg.trans l,r⟩
  · rw [sp,BitVec.toNat_add,st]; change (d.sp-24+32)%2^64 = _; omega
  · rw [ret,a24,ra0]
  · rw [st,k3] at r3
    rw [a8,k14] at r14
    rw [a16,k15] at r15
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
    · simpa [w] using r3
    · exact r5.trans b.r5
    · exact r12.trans b.r12
    · exact r13.trans b.r13
    · simpa [w] using r14
    · simpa [w] using r15
  · rw [m,hp]; exact b.mi
  · rw [m]; exact b.caller
  · rw [m]; exact b.bytes

theorem small_run (e : RuntimeEnv) (init : Initial d frame n o) (lt : n < B) : Success e d frame n o := by
  obtain ⟨s,a,b,p,r14,r3,h,l⟩ := entry e init
  have own := init.2.2.2.2
  rw [Own,ite_eq_left lt] at own
  rw [ite_eq_left lt] at p
  obtain ⟨t,g,⟨m,hp,lg,r4,r5,r12,r13⟩,pc,v⟩ := tagged e s p n lt (r14.trans own.1)
  apply close_run (b.same m hp r4 r5 r12 r13) (a.cat (tail_seg b.mi g (tag_tail n))) pc
  · rw [v,r3]
  · rw [hp,h,own.2]
  · rw [lg,l,T,show n+1-B = 0 by omega]; rfl
  · rw [Routes,ite_eq_left lt]; rfl

def Attempt (e : RuntimeEnv) (d : World) (frame : Store) (n : Nat) (o : State) :=
  Success e d frame n o ∨ ∃ xs k u, Done e d o o xs (.failed k u)

theorem progress_of_run (run : ∀ e d frame n o, RuntimeLaws e d → Initial d frame n o → Attempt e d frame n o) : ProgressProp := by
  intro e d frame n o laws init t reach
  rcases run e d frame n o laws init with ⟨_,_,_,a,_⟩ | ⟨_,_,_,a⟩ <;> exact a.safe reach

theorem joined_of_run (run : ∀ e d frame n o, RuntimeLaws e d → Initial d frame n o → Attempt e d frame n o) : JoinedCountdownProp := by
  refine ⟨scalar_proved,?_⟩
  intro e d frame n o laws init alloc
  rcases run e d frame n o laws init with ⟨_,_,_,a,b⟩ | ⟨xs,k,u,a⟩
  · exact successful_correct a.ends b
  · exact False.elim (((failure_of_progress (progress_of_run run) e d frame n o laws init).1.mpr ⟨xs,k,u,a.ends⟩) alloc)

theorem call_safe {f : Sym} {c : Cell} (sf : SavedFrame d o s) (perm : Permitted d f s c) : Safe e d o s := by
  have facts : sites.lookup s.pc = some f ∧ dead s.pc = false ∧ s.pc ≠ 109 ∧ s.pc ≠ 47 := by
    have a := perm.2.2.1
    cases f <;> simp only [ABI] at a <;> rw [a.1] <;> decide
  obtain ⟨site,dead0,n1,n2⟩ := facts
  have callEq := call_dec (e := e) site
  refine ⟨perm.1,dead0,fun h => False.elim (n1 h),fun h => False.elim (n2 h),?_,?_⟩
  · intro g hg
    obtain rfl := Option.some.inj (hg.symm.trans site)
    exact ⟨sf,c,perm,_,hg,(siteFacts (s.pc,g) (lookup_mem hg)).1,callEq.symm⟩
  · rw [callEq,call]; split
    · exact .inr (.inr ⟨_,_,rfl⟩)
    · exact .inl ⟨_,rfl⟩

def after (s : State) (f : Sym) (r : Reply) : State :=
  ⟨s.pc+5,r.reg,r.flag,r.mem,r.heap,s.log ++ [.call f (args f s) (result f r.reg)]⟩
theorem call_seg {f : Sym} {c : Cell} {r : Reply} (sf : SavedFrame d o s) (perm : Permitted d f s c)
    (hr : e.invoke f s = .ok r) : Seg e d o s [s.pc] (after s f r) := by
  apply one _ (call_safe sf perm)
  have site : sites.lookup s.pc = some f := by
    have a := perm.2.2.1
    cases f <;> simp only [ABI] at a <;> rw [a.1] <;> decide
  rw [call_dec site,call,hr]; rfl

theorem invoke_ok {f : Sym} {c : Cell} (laws : RuntimeLaws e d) (perm : Permitted d f s c) (ne : f ≠ lean_nat_big_sub) :
    ∃ r, e.invoke f s = .ok r ∧ SuccessLaw e d f s c r := by
  have l := (laws f s c perm).2
  cases he : e.invoke f s <;> rw [he] at l
  · exact False.elim (ne l)
  · exact ⟨_,rfl,l⟩

def frontPC : List Nat := [32,37,40,45,47,49,54]
theorem front_run (laws : RuntimeLaws e d) (b : Base d frame o s) (pc : s.pc = 32) {c : Cell}
    (hc : s.heap (s.r 14) = some c) :
    ∃ t, Seg e d o s frontPC t ∧ Base d frame o t ∧ Permitted d lean_nat_big_sub t c ∧
      t.heap = s.heap ∧ t.mem = s.mem ∧ t.r 14 = s.r 14 ∧ t.r 3 = s.r 3 ∧
      t.log = s.log ++ [.call lean_nat_big_eq [s.r 14,1] (some 0)] := by
  let a := {s with pc := 40,r := setReg (setReg s.r 6 1) 7 (s.r 14)}
  have pa : Seg e d o s [32,37] a := by
    have x := plain (o := o) b.mi (s32 e s pc) (by rw [pc]; unfold Plain; decide)
    have y := x.cat (plain b.mi (s37 e _ rfl) (show Plain 37 by unfold Plain; decide))
    rw [pc] at y; exact y
  have per : Permitted d lean_nat_big_eq a c := ⟨b.mi,b.sf.1,⟨rfl,rfl,rfl⟩,hc⟩
  obtain ⟨r,hr,l⟩ := invoke_ok laws per (by decide)
  have k := l.1
  obtain ⟨zero,mm,hh⟩ := l.2.2.2.2
  have big := (b.mi.2.2.2.2.2.2 _ _ hc).2.2.2.2.2.1
  rw [ite_eq_right (by unfold B at big; omega : c.value ≠ 0)] at zero
  let v := after a lean_nat_big_eq r
  have av : Seg e d o a [40] v := call_seg b.sf per hr
  have bv : Base d frame o v := b.same mm hh (k 4 (by decide)) (k 5 (by decide)) (k 12 (by decide)) (k 13 (by decide))
  let w := {v with pc := 47,flag := true}
  have vw : Seg e d o v [45] w := by
    have h := s45 e v rfl
    have z : (v.r 0).toNat % 256 = 0 := zero
    dsimp only at h; rw [z] at h
    exact plain bv.mi h (show Plain 45 by unfold Plain; decide)
  have wx : Seg e d o w [47] {w with pc := 49} := by
    have h : step e linked w = .more {w with pc := 49} := s47 e w rfl
    refine one h ⟨bv.mi,rfl,(by intro bad; cases bad),fun _ => ⟨rfl,_,h,rfl⟩,?_,.inl ⟨_,h⟩⟩
    intro f hf; change none = some f at hf; contradiction
  have xy := wx.cat (plain bv.mi (s49 e _ rfl) (show Plain 49 by unfold Plain; decide))
  have xz := xy.cat (plain bv.mi (s54 e _ rfl) (show Plain 54 by unfold Plain; decide))
  have eq14 : r.reg 14 = s.r 14 := k 14 (by decide)
  refine ⟨_,((pa.cat av).cat vw).cat xz,bv.same rfl rfl rfl rfl rfl rfl,⟨bv.mi,bv.sf.1,⟨rfl,rfl,rfl⟩,?_⟩,hh,mm,eq14,k 3 (by decide),?_⟩
  · change r.heap (r.reg 14) = _; rw [eq14,hh]; exact hc
  · change a.log ++ [.call lean_nat_big_eq [a.r 7,a.r 6] (some (Joined61.w ((r.reg 0).toNat%256)))] = _
    rw [zero]; rfl
#print axioms small_run
#print axioms front_run
end Joined61

-- Freshness and release paths
namespace Joined61
open Sym
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {d : World} {e : RuntimeEnv} {s t u o : State} {xs ys : List Nat} {frame : Store} {n : Nat} {c : Cell}

def RelPC (rc : Nat) := if rc > 1 then [73,75] else [107,109,111,114,119]
def RelEvent (p : W) (rc : Nat) : Event := if rc = 1 then .call lean_dec_ref_cold [p] none else .store p (rc-1)
def Protected (o : State) (frame : Store) (p : W) (c : Cell) :=
  ∀ q v, frame q = some v → ∀ i, extent q v i → ¬(q = o.r 7 ∧ inside q.toNat 4 i) →
    ¬ (if c.rc = 1 then extent p c i else inside p.toNat 4 i)

theorem protect (mi : MemoryInv d s.mem s.heap) (hc : s.heap (s.r 14) = some c)
    (rel : release s.heap (s.r 14) = frame) (orig : c.rc = 1 ∨ s.r 14 = o.r 7) : Protected o frame (s.r 14) c := by
  intro q v hq i he no hit
  obtain ⟨b,hb,sz⟩ := release_sub s.heap (s.r 14) q v (rel.symm ▸ hq)
  have ex : extent q b i := by unfold extent; rw [sz]; exact he
  by_cases eq : q = s.r 14
  · subst q
    split at hit
    next one => rw [← rel,release,hc] at hq; simp [put,one] at hq
    next ne => exact no ⟨orig.resolve_left ne,hit⟩
  obtain ⟨_,_,size,_,_,_,_,_,_,_,ext⟩ := mi.2.2.2.2.2.2 _ _ hc
  have inside' : extent (s.r 14) c i := by
    split at hit
    · exact hit
    unfold extent inside; unfold inside at hit; omega
  exact (ext i inside').2.2.2.2 q b hb eq ex

theorem fresh_release {r : Reply} {p q : W} {m : Nat} (hc : s.heap p = some c)
    (rel : release s.heap p = frame) (fr : Fresh s r q m) :
    r.heap p = some c ∧ Own frame (release r.heap p) q m ∧
    (B ≤ m → ∃ b, release r.heap p q = some b ∧ b.value = m ∧ b.rc = 1) := by
  unfold Fresh at fr; unfold Own
  split at fr
  next lt =>
    rw [fr.2.1,ite_eq_left lt,rel]
    exact ⟨hc,⟨fr.1,rfl⟩,by omega⟩
  next ge =>
    obtain ⟨b,v,one,none',hh,_⟩ := fr
    have ne : q ≠ p := by intro eq; rw [eq,hc] at none'; contradiction
    have hp : r.heap p = some c := by simp [hh,put,Ne.symm ne,hc]
    have hq : release r.heap p q = some b := by simp [release,hp,put,ne,hh]
    rw [ite_eq_right ge]
    refine ⟨hp,⟨⟨b,hq,v⟩,?_⟩,fun _ => ⟨b,hq,v,one⟩⟩
    rw [← rel,release,hq,release,hp,release,hc,hh]
    funext a
    by_cases aq : a = q
    · subst a; simp [put,ne,one,none']
    · simp [put,aq]

theorem fresh_base {r : Reply} (b : Base d frame o s) (_per : Permitted d lean_nat_big_sub s c)
    (rel : release s.heap (s.r 14) = frame) (l : SuccessLaw e d lean_nat_big_sub s c r) :
    Base d frame o (after s lean_nat_big_sub r) := by
  obtain ⟨k,mi,st,ca,_,fr⟩ := l
  apply b.move mi (k 4 (by decide)) (k 5 (by decide)) (k 12 (by decide)) (k 13 (by decide)) st ca
  intro p v hv i hi _
  change r.mem i = s.mem i
  unfold Fresh at fr
  split at fr
  · rw [fr.2.2]
  obtain ⟨cell,_,_,free,hh,same⟩ := fr
  obtain ⟨w,hw,sz⟩ := release_sub _ _ p v (rel.symm ▸ hv)
  have ne : p ≠ r.reg 0 := by intro eq; rw [eq,free] at hw; contradiction
  have hq : r.heap p = some w := by simp [hh,put,ne,hw]
  have he : extent p w i := by unfold extent; rw [sz]; exact hi
  have hp : r.heap (r.reg 0) = some cell := by simp [hh,put]
  exact same i (((mi.2.2.2.2.2.2 _ _ hq).2.2.2.2.2.2.2.2.2.2 i he).2.2.2.2 _ _ hp (Ne.symm ne))

theorem load_rc (b : Base d frame o s) (pc : s.pc = 62) (hc : s.heap (s.r 14) = some c) :
    ∃ t, Seg e d o s [62,65,68,71] t ∧ Base d frame o t ∧ t.pc = (if c.rc = 1 then 107 else 73) ∧
      t.r 0 = w c.rc ∧ t.r 14 = s.r 14 ∧ t.r 15 = s.r 0 ∧ t.r 3 = s.r 3 ∧ t.heap = s.heap ∧ t.log = s.log := by
  have x := plain (o := o) b.mi (s62 e s pc) (by rw [pc]; unfold Plain; decide)
  have y := x.cat (plain b.mi (s65 e _ rfl) (show Plain 65 by unfold Plain; decide))
  have z := y.cat (plain b.mi (s68 e _ rfl) (show Plain 68 by unfold Plain; decide))
  have a := z.cat (plain b.mi (s71 e _ rfl) (show Plain 71 by unfold Plain; decide))
  rw [pc] at a
  obtain ⟨_,_,_,_,_,_,lo,hi,hdr,_⟩ := b.mi.2.2.2.2.2.2 _ _ hc
  refine ⟨_,a,b.same rfl rfl rfl rfl rfl rfl,?_,congrArg w hdr,rfl,rfl,rfl,rfl,rfl⟩
  change (if decide (((w (header s.mem (s.r 14)).toNat).truncate 32).toInt < 2) then 107 else 73) = _
  have val : ((w c.rc).truncate 32).toNat = c.rc := by simp [w,BitVec.truncate]; omega
  rw [hdr,BitVec.toInt,val]
  simp only [decide_eq_true_eq]; split <;> split <;> split <;> omega

theorem release_run (laws : RuntimeLaws e d) (b : Base d frame o s) (hc : s.heap (s.r 14) = some c)
    (prot : Protected o frame (s.r 14) c) (pc : s.pc = if c.rc = 1 then 107 else 73) (rc : s.r 0 = w c.rc) :
    ∃ t, Seg e d o s (RelPC c.rc) t ∧ Base d frame o t ∧ t.pc = 78 ∧ t.heap = release s.heap (s.r 14) ∧
      t.r 15 = s.r 15 ∧ t.r 3 = s.r 3 ∧ t.log = s.log ++ [RelEvent (s.r 14) c.rc] := by
  obtain ⟨_,_,sz,_,_,_,lo,hi,hdr,_,ext⟩ := b.mi.2.2.2.2.2.2 _ _ hc
  by_cases single : c.rc = 1
  · rw [ite_eq_left single] at pc
    rw [single] at rc hdr
    let a := {s with pc := 109,flag := false}
    have pa : Seg e d o s [107] a := by
      have h := s107 e s pc; dsimp only at h; rw [rc] at h
      have g := plain (o := o) b.mi h (by rw [pc]; unfold Plain; decide)
      rw [pc] at g; exact g
    have av : Seg e d o a [109] {a with pc := 111} := by
      have h : step e linked a = .more {a with pc := 111} := s109 e a rfl
      refine one h ⟨b.mi,rfl,fun _ => ⟨rfl,_,h,rfl⟩,(by intro bad; cases bad),?_,.inl ⟨_,h⟩⟩
      intro f hf; change none = some f at hf; contradiction
    let v := {a with pc := 114,r := setReg a.r 7 (a.r 14)}
    have pv : Seg e d o s [107,109,111] v := (pa.cat av).cat (plain b.mi (s111 e _ rfl) (show Plain 111 by unfold Plain; decide))
    have per : Permitted d lean_dec_ref_cold v c := ⟨b.mi,b.sf.1,⟨rfl,rfl,hdr⟩,hc⟩
    obtain ⟨r,hr,l⟩ := invoke_ok laws per (by decide)
    obtain ⟨k,mi,st,ca,hh,same⟩ := l
    let u := after v lean_dec_ref_cold r
    have bu : Base d frame o u := by
      apply b.move mi (k 4 (by decide)) (k 5 (by decide)) (k 12 (by decide)) (k 13 (by decide)) st ca
      intro p w hp i he no
      have out := prot p w hp i he no
      rw [ite_eq_left single] at out
      exact same i out
    have pu : Seg e d o v [114] u := call_seg b.sf per hr
    have pt := (pv.cat pu).cat (plain mi (s119 e _ rfl) (show Plain 119 by unfold Plain; decide))
    rw [RelPC,ite_eq_right (by omega : ¬ c.rc > 1),RelEvent,ite_eq_left single]
    exact ⟨_,pt,bu.same rfl rfl rfl rfl rfl rfl,rfl,hh,k 15 (by decide),k 3 (by decide),rfl⟩
  · rw [ite_eq_right single] at pc
    let a := {s with pc := 75,r := setReg s.r 0 (w (c.rc-1))}
    have val : (((w c.rc).truncate 32)-1).toNat = c.rc-1 := by
      rw [BitVec.toNat_sub]; simp [w,BitVec.truncate]; omega
    have pa : Seg e d o s [73] a := by
      have h := s73 e s pc; dsimp only at h; rw [rc,val] at h
      have g := plain (o := o) b.mi h (by rw [pc]; unfold Plain; decide)
      rw [pc] at g; exact g
    let t := {a with pc := 78,mem := write s.mem (s.r 14).toNat 4 (c.rc-1),heap := release s.heap (s.r 14),log := s.log ++ [Event.store (s.r 14) (c.rc-1)]}
    have ht : step e linked a = .more t := by
      have v : (a.r 0).toNat % 2^32 = c.rc-1 := by change (c.rc-1)%2^64%2^32 = _; omega
      rw [s75 e a rfl]; dsimp only [saveCount]; rw [v]
      have he : a.heap (a.r 14) = some c := hc
      rw [he]; unfold t; rw [release,hc]; simp only [ite_eq_right single]; rfl
    have mi := inv_release b.mi hc
    rw [ite_eq_right single] at mi
    rw [RelPC,ite_eq_left (by omega : c.rc > 1),RelEvent,ite_eq_right single]
    refine ⟨t,pa.cat (plain b.mi ht (show Plain 75 by unfold Plain; decide)),?_,rfl,rfl,rfl,rfl,rfl⟩
    have ar : ∀ i, inside (s.r 14).toNat 4 i → extent (s.r 14) c i := by unfold extent inside; omega
    apply b.move (t := t) mi rfl rfl rfl rfl
    · exact fun i hi => write_out fun ha => (ext i (ar i ha)).2.1 hi
    · exact fun i hi => write_out fun ha => (ext i (ar i ha)).2.2.2.1 hi
    · intro p v hp i he no
      have out := prot p v hp i he no; rw [ite_eq_right single] at out
      exact write_out out
#print axioms release_run
end Joined61

-- One heap iteration and handoff
namespace Joined61
open Sym
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {d : World} {e : RuntimeEnv} {s t u o : State} {xs ys : List Nat} {frame : Store} {n m : Nat} {c : Cell}

def midPC (rc : Nat) := frontPC ++ [57] ++ [62,65,68,71] ++ RelPC rc ++ [78,82]
def midLog (p q : W) (rc : Nat) : List Event := [.call lean_nat_big_eq [p,1] (some 0),.call lean_nat_big_sub [p,3] (some q),RelEvent p rc]
def FailRun (e : RuntimeEnv) (d : World) (o s : State) := ∃ xs k u, Done e d o s xs (.failed k u)
theorem mid_run (laws : RuntimeLaws e d) (b : Base d frame o s) (pc : s.pc = 32) (hc : s.heap (s.r 14) = some c)
    (rel : release s.heap (s.r 14) = frame) (orig : c.rc = 1 ∨ s.r 14 = o.r 7) (cv : c.value = m+1) :
    FailRun e d o s ∨ ∃ t, Seg e d o s (midPC c.rc) t ∧ Base d frame o t ∧ t.pc = (if m < B then 156 else 84) ∧
      t.r 15 = predPtr e m ∧ t.r 3 = s.r 3 ∧ t.log = s.log ++ midLog (s.r 14) (predPtr e m) c.rc ∧
      Own frame t.heap (t.r 15) m ∧ (B ≤ m → ∃ v, t.heap (t.r 15) = some v ∧ v.value = m ∧ v.rc = 1) := by
  obtain ⟨a,pa,ba,per,ha,_,a14,a3,la⟩ := front_run laws b pc hc
  obtain ⟨ap,arg,a6⟩ := per.2.2.1
  cases he : e.invoke lean_nat_big_sub a with
  | error k =>
    left
    refine ⟨frontPC ++ [a.pc],k,{a with log := a.log ++ [Event.failed lean_nat_big_sub (args lean_nat_big_sub a) k]},_,a,pa,rfl,call_safe ba.sf per,?_,by intro; simp⟩
    rw [sub_step e a ap,call,he]
  | ok r =>
    right
    have l := (laws _ _ _ per).2; rw [he] at l
    change SuccessLaw e d lean_nat_big_sub a c r at l
    have ar : release a.heap (a.r 14) = frame := by rw [ha,a14,rel]
    let v := after a lean_nat_big_sub r
    have bv := fresh_base ba per ar l
    have pv : Seg e d o a [57] v := by have z := call_seg ba.sf per he; rw [ap] at z; exact z
    obtain ⟨k,_,_,_,ptr,fr⟩ := l
    rw [cv,Nat.add_sub_cancel] at ptr fr
    have v14 : v.r 14 = s.r 14 := (k 14 (by decide)).trans a14
    have v3 : v.r 3 = s.r 3 := (k 3 (by decide)).trans a3
    have v0 : v.r 0 = predPtr e m := ptr
    obtain ⟨hp,own,fresh⟩ := fresh_release (p := a.r 14) (by rw [ha,a14]; exact hc) ar fr
    have hp' : v.heap (v.r 14) = some c := by rw [v14,← a14]; exact hp
    have vp : v.pc = 62 := by simp [v,after,ap]
    obtain ⟨w,pw,bw,wp,wr,w14,w15,w3,hw,lw⟩ := load_rc (e := e) bv vp hp'
    have wh : w.heap (w.r 14) = some c := by rw [hw,w14]; exact hp'
    have pr := protect (o := o) b.mi hc rel orig
    rw [← v14,← w14] at pr
    obtain ⟨z,pz,bz,zp,hz,z15,z3,lz⟩ := release_run laws bw wh pr wp wr
    rw [hw,w14,v14,← a14] at hz
    rw [w15] at z15
    have zo : Own frame z.heap (z.r 15) m := by rw [hz,z15]; exact own
    have zf : B ≤ m → ∃ v, z.heap (z.r 15) = some v ∧ v.value = m ∧ v.rc = 1 := by rw [hz,z15]; exact fresh
    have bit : ((z.r 15 &&& 1) == 0) = decide (¬m < B) := by
      unfold Own at zo; split at zo
      next lt => rw [zo.1,tagbit m lt]; simp [lt]
      next ge => obtain ⟨⟨u,hu,_⟩,_⟩ := zo; rw [evenbit _ (bz.mi.2.2.2.2.2.2 _ _ hu).2.1]; simp [ge]
    have x := plain (o := o) bz.mi (s78 e z zp) (by rw [zp]; unfold Plain; decide)
    have y := x.cat (plain bz.mi (s82 e _ rfl) (show Plain 82 by unfold Plain; decide))
    rw [zp] at y
    refine ⟨_,(((pa.cat pv).cat pw).cat pz).cat y,bz.same rfl rfl rfl rfl rfl rfl,?_,z15.trans v0,
      z3.trans (w3.trans v3),?_,zo,zf⟩
    · change (if (!((z.r 15 &&& 1) == 0)) then 156 else 84) = _
      rw [bit]; by_cases lt : m < B <;> simp [lt]
    · change z.log = _
      rw [lz,lw,w14,v14]
      change (a.log ++ [Event.call lean_nat_big_sub [a.r 7,a.r 6] (some (r.reg 0))]) ++ _ = _
      rw [la,arg,a14,a6,ptr]; simp [midLog]

def bigPC : List Nat := [84,87,92,95,99,102,105]
def lastPC : List Nat := [156,159,163,167,170,173,176]
theorem big_run (laws : RuntimeLaws e d) (b : Base d frame o s) (pc : s.pc = 84) (hc : s.heap (s.r 15) = some c) :
    ∃ t, Seg e d o s bigPC t ∧ Base d frame o t ∧ t.pc = 32 ∧ t.r 14 = s.r 15 ∧
      t.r 3 = mix (s.r 3) c.value ∧ t.heap = s.heap ∧ t.log = s.log ++ [.call lean_uint64_of_big_nat [s.r 15] (some (w c.value))] := by
  let a := {s with pc := 87,r := setReg s.r 7 (s.r 15)}
  have pa : Seg e d o s [84] a := by
    have h := plain (o := o) b.mi (s84 e s pc) (by rw [pc]; unfold Plain; decide); rw [pc] at h; exact h
  have per : Permitted d lean_uint64_of_big_nat a c := ⟨b.mi,b.sf.1,⟨rfl,rfl⟩,hc⟩
  obtain ⟨r,hr,l⟩ := invoke_ok laws per (by decide)
  obtain ⟨k,mi,_,_,val,mm,hh,_⟩ := l
  let v := after a lean_uint64_of_big_nat r
  have pv : Seg e d o a [87] v := call_seg b.sf per hr
  have bv : Base d frame o v := b.same mm hh (k 4 (by decide)) (k 5 (by decide)) (k 12 (by decide)) (k 13 (by decide))
  have x := (pa.cat pv).cat (plain mi (s92 e _ rfl) (show Plain 92 by unfold Plain; decide))
  have y := x.cat (plain mi (s95 e _ rfl) (show Plain 95 by unfold Plain; decide))
  have z := y.cat (plain mi (s99 e _ rfl) (show Plain 99 by unfold Plain; decide))
  have j := z.cat (plain mi (s102 e _ rfl) (show Plain 102 by unfold Plain; decide))
  have f := j.cat (plain mi (s105 e _ rfl) (show Plain 105 by unfold Plain; decide))
  refine ⟨_,f,bv.same rfl rfl rfl rfl rfl rfl,rfl,k 15 (by decide),?_,hh,?_⟩
  · change r.reg 3 ^^^ ((r.reg 0 + r.reg 3) <<< 5) = _
    rw [val,k 3 (by decide),BitVec.add_comm]; rfl
  · change s.log ++ [Event.call lean_uint64_of_big_nat [s.r 15] (some (r.reg 0))] = _; rw [val]

theorem last_run (e : RuntimeEnv) (b : Base d frame o s) (pc : s.pc = 156) (r15 : s.r 15 = box (B-1)) :
    ∃ t, Seg e d o s lastPC t ∧ Base d frame o t ∧ t.pc = 182 ∧ t.r 14 = w (B-1) ∧
      t.r 3 = mix (s.r 3) (B-1) ∧ t.heap = s.heap ∧ t.log = s.log := by
  have x := plain (o := o) b.mi (s156 e s pc) (by rw [pc]; unfold Plain; decide)
  have y := x.cat (plain b.mi (s159 e _ rfl) (show Plain 159 by unfold Plain; decide))
  have z := y.cat (plain b.mi (s163 e _ rfl) (show Plain 163 by unfold Plain; decide))
  have j := z.cat (plain b.mi (s167 e _ rfl) (show Plain 167 by unfold Plain; decide))
  have f := j.cat (plain b.mi (s170 e _ rfl) (show Plain 170 by unfold Plain; decide))
  have g := f.cat (plain b.mi (s173 e _ rfl) (show Plain 173 by unfold Plain; decide))
  have h := g.cat (plain b.mi (s176 e _ rfl) (show Plain 176 by unfold Plain; decide))
  rw [pc] at h
  have eq : s.r 15 >>> 1 = w (B-1) := by rw [r15,unbox _ (by unfold B; omega)]
  refine ⟨_,h,b.same rfl rfl rfl rfl rfl rfl,?_,eq,?_,rfl,rfl⟩
  · change (if (s.r 15 >>> 1 == 0) then 353 else 182) = _
    rw [eq,wz (by unfold B; omega)]; rfl
  · change s.r 3 ^^^ (((s.r 15 >>> 1)+s.r 3) <<< 5) = _; rw [eq,BitVec.add_comm]; rfl
#print axioms mid_run
end Joined61

-- Trace recurrence and universal execution
namespace Joined61
open Sym
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {d : World} {e : RuntimeEnv} {s t u o : State} {xs ys : List Nat} {frame : Store} {n m : Nat} {c : Cell}

theorem flat_eq {α : Type} {xs : List Nat} {f g : Nat → List α} (h : ∀ i ∈ xs, f i = g i) : xs.flatMap f = xs.flatMap g := by
  rw [List.flatMap_def,List.flatMap_def,List.map_congr_left h]
theorem trace_succ (m : Nat) (ge : B ≤ m+1) (e : RuntimeEnv) (p : W) (rc : Nat) :
    T (m+1) ⟨e,p,rc⟩ = iteration p (predPtr e m) rc m ++ T m ⟨e,e.addr m,1⟩ := by
  unfold T
  rw [show m+1+1-B = (m+1-B)+1 by omega,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
  simp only [Nat.sub_zero,Nat.add_sub_cancel,ite_true]
  refine congrArg (fun (q : List Event) => iteration p (predPtr e m) rc m ++ q) ?_
  apply flat_eq
  intro j hj
  have lt := List.mem_range.mp hj
  simp only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_succ_eq_sub]
  split
  next z => subst j; rw [Nat.sub_zero, Nat.sub_add_cancel (by unfold B at lt; omega : 1 ≤ m)]
  · rfl

theorem heap_succ (m : Nat) (ge : B ≤ m+1) (rc : Nat) :
    heapPCs (m+1) rc = midPC rc ++ (if m < B then lastPC else bigPC) ++ heapPCs m 1 := by
  unfold heapPCs
  rw [show m+1+1-B = (m+1-B)+1 by omega,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
  have hc : ∀ (a c b d : List Nat), a = c → b = d → a ++ b = c ++ d := fun _ _ _ _ h1 h2 => by rw [h1,h2]
  refine hc _ _ _ _ ?_ ?_
  · simp only [true_and,show 0 < m+1-B ↔ ¬m < B by omega]
    by_cases h : m < B <;> simp [h,midPC,frontPC,RelPC,lastPC,bigPC]
  · apply flat_eq
    intro j hj
    simp only [Nat.succ_ne_zero,false_and,ite_false,show ¬1 > 1 by decide,and_false,
      show j.succ < m+1-B ↔ j < m-B by omega]

theorem FailRun.pre (a : Seg e d o s xs t) (f : FailRun e d o t) : FailRun e d o s := by
  obtain ⟨fxs,fk,fu,x⟩ := f
  obtain ⟨dz,du,dh,rfl,ds,dg,dk⟩ := x
  exact ⟨_,_,_,⟨_,du,a.cat dh,(List.append_assoc ..).symm,ds,dg,dk⟩⟩

def HeapEnd (e : RuntimeEnv) (d : World) (frame : Store) (o s : State) (n rc : Nat) :=
  ∃ t, Seg e d o s (heapPCs n rc) t ∧ Base d frame o t ∧ t.pc = 182 ∧ t.r 14 = w (B-1) ∧
    countdown (B-1) (t.r 3) = countdown n (s.r 3) ∧ t.heap = frame ∧
    t.log = s.log ++ T n ⟨e,s.r 14,rc⟩ ∧
    ∃ u, Reaches e s u ∧ u.pc = 156 ∧ u.r 15 = w (limit-1) ∧ u.heap = frame

theorem heap_run (laws : RuntimeLaws e d) (n : Nat) (b : Base d frame o s) (pc : s.pc = 32)
    (hc : s.heap (s.r 14) = some c) (rel : release s.heap (s.r 14) = frame)
    (orig : c.rc = 1 ∨ s.r 14 = o.r 7) (cv : c.value = n) :
    FailRun e d o s ∨ HeapEnd e d frame o s n c.rc := by
  induction n generalizing s c with
  | zero =>
    have big := (b.mi.2.2.2.2.2.2 _ _ hc).2.2.2.2.2.1
    unfold B at big; omega
  | succ m ih =>
    have ge : B ≤ m+1 := cv ▸ (b.mi.2.2.2.2.2.2 _ _ hc).2.2.2.2.2.1
    rcases mid_run laws b pc hc rel orig cv with fail | ⟨u,pu,bu,up,u15,u3,lu,own,fresh⟩
    · exact .inl fail
    by_cases lt : m < B
    · right
      rw [ite_eq_left lt] at up
      rw [Own,ite_eq_left lt] at own
      have eq : m = B-1 := by omega
      have ptr : u.r 15 = box (B-1) := own.1.trans (congrArg box eq)
      obtain ⟨t,pt,bt,tp,t14,t3,ht,tl⟩ := last_run e bu up ptr
      have route : heapPCs (m+1) c.rc = midPC c.rc ++ lastPC := by
        rw [heap_succ m ge,ite_eq_left lt,heapPCs,show m+1-B = 0 by omega,List.range_zero,List.flatMap_nil,List.append_nil]
      refine ⟨t,route.symm ▸ pu.cat pt,bt,tp,t14,?_,ht.trans own.2,?_,u,⟨_,pu.1⟩,up,ptr,own.2⟩
      · rw [t3,u3,← eq,countdown]
      · rw [tl,lu,trace_succ m ge]; simp [iteration,midLog,RelEvent,lt,T,show m+1-B = 0 by omega]
    · rw [ite_eq_right lt] at up
      obtain ⟨v,hv,vv,one⟩ := fresh (Nat.le_of_not_lt lt)
      obtain ⟨a,pa,ba,ap,a14,a3,ha,la⟩ := big_run laws bu up hv
      rw [Own,ite_eq_right lt] at own
      have ac : a.heap (a.r 14) = some v := by rw [ha,a14,hv]
      have ar : release a.heap (a.r 14) = frame := by rw [ha,a14]; exact own.2
      rcases ih ba ap ac ar (.inl one) vv with fail | ⟨t,pt,bt,tp,t14,t3,ht,tl,z,⟨zs,reach⟩,zp,z15,hz⟩
      · exact .inl (FailRun.pre (pu.cat pa) fail)
      right
      rw [one] at pt tl
      have path := (pu.cat pa).cat pt
      unfold HeapEnd
      rw [heap_succ m ge,ite_eq_right lt]
      refine ⟨t,path,bt,tp,t14,?_,ht,?_,z,⟨_,(pu.cat pa).1.cat reach⟩,zp,z15,hz⟩
      · rw [t3,a3,u3,vv]; rfl
      · rw [tl,la,lu,a14,u15,vv,trace_succ m ge]
        simp [iteration,midLog,RelEvent,lt,predPtr,List.append_assoc]

theorem heap_entry (e : RuntimeEnv) (init : Initial d frame n o) (ge : B ≤ n) :
    ∃ s c, Seg e d o o (pro ++ [17]) s ∧ Base d frame o s ∧ s.pc = 32 ∧ s.r 14 = o.r 7 ∧
      s.r 3 = o.r 6 ∧ s.heap = o.heap ∧ s.log = [] ∧ s.heap (s.r 14) = some c ∧
      release s.heap (s.r 14) = frame ∧ c.value = n ∧ (header o.mem (o.r 7)).toNat = c.rc := by
  obtain ⟨t,a,b,pc,r14,r3,h,l⟩ := entry e init
  have own := init.2.2.2.2
  rw [Own,ite_eq_right (Nat.not_lt.mpr ge)] at own
  obtain ⟨⟨c,hc,v⟩,rel⟩ := own
  rw [ite_eq_right (Nat.not_lt.mpr ge)] at pc
  have p := a.cat (plain b.mi (s17 e t pc) (by rw [pc]; unfold Plain; decide))
  rw [pc] at p
  refine ⟨_,c,p,b.same rfl rfl rfl rfl rfl rfl,rfl,r14,r3,h,l,?_,?_,v,(init.2.2.2.1.2.2.2.2.2.2 _ _ hc).2.2.2.2.2.2.2.2.1⟩
  · change t.heap (t.r 14) = _; rw [h,r14,hc]
  · change release t.heap (t.r 14) = _; rw [h,r14,rel]

theorem run_all (e : RuntimeEnv) (d : World) (frame : Store) (n : Nat) (o : State)
    (laws : RuntimeLaws e d) (init : Initial d frame n o) : Attempt e d frame n o := by
  by_cases lt : n < B
  · exact .inl (small_run e init lt)
  obtain ⟨s,c,a,b,pc,r14,r3,_,l,hc,rel,v,hdr⟩ := heap_entry e init (Nat.le_of_not_lt lt)
  rcases heap_run laws n b pc hc rel (.inr r14) v with fail | ⟨t,pt,bt,tp,t14,t3,ht,tl,_⟩
  · exact .inr (FailRun.pre a fail)
  left
  obtain ⟨u,pu,⟨mm,hh,lg,r4,r5,r12,r13,_⟩,up,val⟩ := body e t tp (B-1) (by unfold B; omega) t14
  apply close_run (bt.same mm hh r4 r5 r12 r13) ((a.cat pt).cat (tail_seg bt.mi pu (body_tail _))) up
  · rw [val,t3,r3]
  · rw [hh,ht]
  · rw [lg,tl,l,List.nil_append,r14,← hdr]; rfl
  · simp only [Routes,context,ite_eq_right lt,hdr,List.append_assoc,pro]

theorem progress_proved : ProgressProp := progress_of_run run_all
theorem joined_proved : JoinedCountdownProp := joined_of_run run_all
theorem failure_proved : FailureProp := failure_of_progress progress_proved
#print axioms progress_proved
#print axioms joined_proved
#print axioms failure_proved
end Joined61

-- Witness runtime and memory model
namespace Joined61
open Sym
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {d : World} {e : RuntimeEnv} {s t u o : State} {xs ys : List Nat} {frame : Store} {n m : Nat} {c : Cell}

def world : World := ⟨0,520,fun _ => False⟩
def ram (a : Nat) : Byte := if a < 376 then ⟨BitVec.ofNat 8 (code[a]?.getD 0),true,false,true⟩ else ⟨0,true,true,false⟩
def emptyH : Store := fun _ => none
def ptr : W := w 640
def newPtr : W := w 704
def cell (n rc : Nat) : Cell := ⟨n,rc,16⟩
def fill (m : Mem) (p n rc : Nat) := write (write m p 4 rc) (p+8) 8 n
def mem0 (n rc : Nat) := fill ram 640 n rc
def heap0 (n rc : Nat) := put emptyH ptr (some (cell n rc))
def initS (n rc : Nat) : State := ⟨0,setReg (setReg (fun _ => 0) 4 (w 520)) 7 ptr,false,mem0 n rc,heap0 n rc,[]⟩

theorem ram_inv : MemoryInv world ram emptyH := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,by simp [emptyH]⟩
  · intro i hi
    have len : i < code.length := by rw [tiling_proved.1]; exact hi
    have small : ∀ a ∈ code, a < 256 := by decide +kernel
    have h := small _ (List.getElem_mem len)
    simp [world,ram,hi,List.getElem?_eq_getElem len,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
  · intro a ha
    change 488 ≤ a ∧ a < 528 at ha
    simp [world,ram,show ¬ a < 376 by omega,rwByte,text,inside]

theorem fill_out (m : Mem) (p n rc i : Nat) (no : ¬inside p 16 i) : fill m p n rc i = m i := by
  unfold fill; unfold inside at no
  rw [write_out (by unfold inside; omega),write_out (by unfold inside; omega)]

theorem install {m : Mem} {h : Store} {p : W} {n rc : Nat} (mi : MemoryInv world m h)
    (low : 600 ≤ p.toNat) (up : p.toNat + 16 ≤ limit) (al : p.toNat % 8 = 0)
    (big : B ≤ n) (bd : n < limit) (lo : 1 ≤ rc) (hi : rc < 2^31)
    (clean : ∀ i, inside p.toNat 16 i → rwByte (m i) ∧ ∀ q v, h q = some v → ¬extent q v i) :
    MemoryInv world (fill m p.toNat n rc) (put h p (some (cell n rc))) := by
  have out (i : Nat) (small : i < 600) : fill m p.toNat n rc i = m i := fill_out _ _ _ _ _ (by unfold inside; omega)
  refine ⟨mi.1,mi.2.1,mi.2.2.1,mi.2.2.2.1,?_,?_,?_⟩
  · intro i h; rw [out _ (by change 0+i < 600; omega)]; exact mi.2.2.2.2.1 i h
  · intro i h; rw [out _ (by change 488 ≤ i ∧ i < 528 at h; omega)]; exact mi.2.2.2.2.2.1 i h
  intro q v hv
  by_cases eq : q = p
  · subst q; simp only [put,ite_true,Option.some.injEq] at hv; subst v
    refine ⟨?_,al,Nat.le_refl _,(by change 16 % 8 = 0; decide),up,big,lo,hi,?_,?_,?_⟩
    · intro z; rw [z] at low; contradiction
    · have eq : read (fill m p.toNat n rc) p.toNat 4 = rc := by
        unfold fill
        rw [read_eq (m := write m p.toNat 4 rc) (fun i h => write_out (by unfold inside at *; omega)),read_write _ _ _ _ (by omega)]
      rw [header,eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; rfl
    · exact read_write _ _ _ _ bd
    · intro i he
      change p.toNat ≤ i ∧ i < p.toNat+16 at he
      obtain ⟨r,empty⟩ := clean i he
      refine ⟨write_rw (write_rw r),?_,?_,fun h => h,?_⟩
      · change ¬(488 ≤ i ∧ i < 528); omega
      · change ¬(0 ≤ i ∧ i < 376); omega
      · intro q b hb ne; exact empty _ _ (by simpa [put,ne] using hb)
  · have hq : h q = some v := by simpa [put,eq] using hv
    obtain ⟨pn,al',sz,mul,lim,big',lo',up',hdr,rd,ext⟩ := mi.2.2.2.2.2.2 _ _ hq
    have out' (i : Nat) (he : extent q v i) : fill m p.toNat n rc i = m i :=
      fill_out _ _ _ _ i fun hit => (clean i hit).2 _ _ hq he
    refine ⟨pn,al',sz,mul,lim,big',lo',up',?_,?_,?_⟩
    · unfold header; rw [read_eq (m := m) (fun i he => out' i (by unfold extent inside; unfold inside at he; omega))]; exact hdr
    · rw [read_eq (m := m) (fun i he => out' i (by unfold extent inside; unfold inside at he; omega))]; exact rd
    · intro i he; rw [out' i he]
      obtain ⟨r,st,tx,ca,ds⟩ := ext i he
      refine ⟨r,st,tx,ca,?_⟩
      intro a b hb ne
      by_cases ap : a = p
      · subst a; simp [put] at hb; subst b; exact fun hit => (clean i hit).2 _ _ hq he
      exact ds _ _ (by simpa [put,ap] using hb) ne

theorem init_heap (n rc : Nat) (big : B ≤ n) (bd : n < limit) (lo : 1 ≤ rc) (hi : rc < 2^31) :
    Initial world (release (heap0 n rc) ptr) n (initS n rc) := by
  have mi : MemoryInv world (mem0 n rc) (heap0 n rc) := by
    apply install (p := ptr) ram_inv (by decide) (by decide) (by decide) big bd lo hi
    intro i he; change 640 ≤ i ∧ i < 656 at he
    simp [emptyH,ram,show ¬ i < 376 by omega,rwByte]
  refine ⟨rfl,rfl,rfl,mi,?_⟩
  rw [Own,ite_eq_right (Nat.not_lt.mpr big)]
  exact ⟨⟨cell n rc,rfl,rfl⟩,rfl⟩

def available (s : State) := s.heap newPtr = none ∧
  ∀ i, inside newPtr.toNat 16 i → rwByte (s.mem i) ∧ ∀ q v, s.heap q = some v → ¬extent q v i

open Classical in
noncomputable def answer (mode : Option Failure) (f : Sym) (s : State) (c : Cell) : Except Failure Reply :=
  let ok := fun (x : W) (m : Mem) (h : Store) => Except.ok (ε := Failure) (Reply.mk (setReg s.r 0 x) false m h)
  match f with
  | lean_nat_big_eq => ok 0 s.mem s.heap
  | lean_uint64_of_big_nat => ok (w c.value) s.mem s.heap
  | lean_dec_ref_cold => ok 0 s.mem (release s.heap (s.r 7))
  | lean_nat_big_sub =>
    if c.value-1 < B then match mode with
      | some k => .error k
      | none => ok (box (c.value-1)) s.mem s.heap
    else if c.value-1 = B ∧ available s then
      ok newPtr (fill s.mem newPtr.toNat B 1) (put s.heap newPtr (some (cell B 1)))
    else .error .allocation
noncomputable def env (mode : Option Failure) : RuntimeEnv := ⟨fun _ => newPtr,fun f s =>
  match s.heap (s.r 7) with | none => .error .abort | some c => answer mode f s c⟩

theorem keep0 (r : Reg) (x : W) : Keep r (setReg r 0 x) := by
  intro j hj; have ne : 0 ≠ j := by simp at hj; omega
  simp [setReg,ne]

theorem env_laws (mode : Option Failure) : RuntimeLaws (env mode) world := by
  intro f s c perm
  obtain ⟨mi,_,abi,hc⟩ := perm
  have site : sites.lookup s.pc = some f := by cases f <;> simp only [ABI] at abi <;> rw [abi.1] <;> decide
  refine ⟨⟨_,f,site,(siteFacts (s.pc,f) (lookup_mem site)).1,rfl⟩,?_⟩
  obtain ⟨_,_,_,_,_,big,_,_,hdr,_⟩ := mi.2.2.2.2.2.2 _ _ hc
  simp only [env,hc]
  cases f with
  | lean_nat_big_eq =>
    have ne : c.value ≠ 0 := by unfold B at big; omega
    dsimp only [answer,SuccessLaw]; rw [ite_eq_right ne]
    exact ⟨keep0 _ _,mi,fun _ _ => rfl,fun _ _ => rfl,rfl,rfl,rfl⟩
  | lean_uint64_of_big_nat =>
    dsimp only [answer,SuccessLaw]
    exact ⟨keep0 _ _,mi,fun _ _ => rfl,fun _ _ => rfl,rfl,rfl,rfl,fun _ a => a⟩
  | lean_dec_ref_cold =>
    have one : c.rc = 1 := hdr.symm.trans abi.2.2
    have inv := inv_release mi hc
    rw [ite_eq_left one] at inv
    dsimp only [answer,SuccessLaw]
    exact ⟨keep0 _ _,inv,fun _ _ => rfl,fun _ _ => rfl,rfl,fun _ _ => rfl⟩
  | lean_nat_big_sub =>
    dsimp only [answer]
    by_cases sm : c.value-1 < B
    · rw [ite_eq_left sm]
      cases mode with
      | some => rfl
      | none =>
        dsimp only [SuccessLaw,Fresh,predPtr]; rw [ite_eq_left sm,ite_eq_left sm]
        exact ⟨keep0 _ _,mi,fun _ _ => rfl,fun _ _ => rfl,rfl,rfl,rfl,rfl⟩
    · rw [ite_eq_right sm]
      by_cases yes : c.value-1 = B ∧ available s
      · rw [ite_eq_left yes]
        obtain ⟨eq,free,clean⟩ := yes
        have inv := install (p := newPtr) (n := B) (rc := 1) mi (by decide) (by decide) (by decide) (Nat.le_refl _) (by decide) (by decide) (by decide) clean
        dsimp only [SuccessLaw,Fresh,predPtr]; rw [ite_eq_right sm,ite_eq_right sm]
        refine ⟨keep0 _ _,inv,?_,fun _ h => False.elim h,rfl,cell B 1,eq.symm,rfl,free,rfl,fun i h => fill_out _ _ _ _ i h⟩
        intro i he; change 488 ≤ i ∧ i < 528 at he
        exact fill_out _ _ _ _ i (by change ¬ (704 ≤ i ∧ i < 720); omega)
      · rw [ite_eq_right yes]
#print axioms env_laws
end Joined61

-- Reachability of the allocation call
namespace Joined61
open Sym
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {d : World} {e : RuntimeEnv} {s t u o : State} {xs ys : List Nat} {frame : Store} {n m : Nat} {c : Cell}

theorem adequate_of_end {ra : W} (laws : RuntimeLaws e d) (init : Initial d frame n o)
    (a : Ends e o xs (.returned t ra)) : AdequateAlloc e o := by
  apply Classical.byContradiction
  intro no
  obtain ⟨fxs,fk,fu,b⟩ := (failure_proved e d frame n o laws init).1.mp no
  have hu : xs = fxs ∧ StepOutcome.returned t ra = StepOutcome.failed fk fu := by
    obtain ⟨ps,pst,ph,rfl,pk⟩ := a
    obtain ⟨qs,qst,qg,rfl,ql⟩ := b
    obtain ⟨pz,rfl,pp⟩ := deterministic ph pk (by intro; simp) qg
    cases pz with
    | nil => obtain rfl := pp.empty; exact ⟨by simp,pk.symm.trans ql⟩
    | cons => obtain ⟨_,pv,phv,_⟩ := pp.front; exact False.elim ((by intro; simp : Terminal (StepOutcome.failed fk fu)) pv (ql.symm.trans phv))
  have z := hu.2
  contradiction

theorem tagged_wit (n : Nat) (lt : n < B) : TaggedWitness (env none) world n := by
  let o : State := ⟨0,setReg (setReg (fun _ => 0) 4 (w 520)) 7 (box n),false,ram,emptyH,[]⟩
  have init : Initial world emptyH n o := by
    refine ⟨rfl,rfl,rfl,ram_inv,?_⟩; rw [Own,ite_eq_left lt]; exact ⟨rfl,rfl⟩
  obtain ⟨xs,t,ra,a,p⟩ := small_run (env none) init lt
  refine ⟨_,_,_,_,_,init,rfl,adequate_of_end (env_laws none) init a.ends,a.ends,p,?_⟩
  rw [p.2.2.2.2.2.2.2.2.2.1,T,show n+1-B = 0 by omega]; rfl

def pre57 := pro ++ [17] ++ frontPC
theorem reach57 (mode : Option Failure) (n rc : Nat) (big : B ≤ n) (bd : n < limit) (lo : 1 ≤ rc) (hi : rc < 2^31) :
    ∃ t, Path (env mode) linked (initS n rc) pre57 t ∧ t.pc = 57 ∧ t.r 7 = ptr ∧ t.r 6 = 3 ∧
      t.heap = heap0 n rc ∧ t.log = [.call lean_nat_big_eq [ptr,1] (some 0)] ∧ available t := by
  have init := init_heap n rc big bd lo hi
  obtain ⟨s,c,a,b,pc,r14,_,h,l,hc,_,_,_⟩ := heap_entry (env mode) init big
  obtain ⟨t,pt,_,per,ht,mt,rt,_,lt⟩ := front_run (env_laws mode) b pc hc
  obtain ⟨p,arg,r6⟩ := per.2.2.1
  have heap : t.heap = heap0 n rc := ht.trans h
  refine ⟨t,a.1.cat pt.1,p,arg.trans (rt.trans r14),r6,heap,by rw [lt,l,r14]; rfl,?_⟩
  unfold available; rw [heap,mt]
  constructor
  · simp [heap0,put,emptyH,show newPtr ≠ ptr by decide +kernel]
  intro i he
  change 704 ≤ i ∧ i < 720 at he
  have eq : s.mem i = (initS n rc).mem i := by
    have path := a.1
    change Path _ _ _ [0,2,4,5,8,11,15,17] _ at path
    obtain ⟨_,v,hv,g⟩ := path.front
    rw [s0 _ _ rfl] at hv; cases hv
    obtain ⟨_,v,hv,g1⟩ := g.front
    rw [s2 _ _ rfl] at hv; cases hv
    obtain ⟨_,v,hv,g2⟩ := g1.front
    rw [s4 _ _ rfl] at hv; cases hv
    obtain ⟨_,v,hv,g3⟩ := g2.front
    rw [s5 _ _ rfl] at hv; cases hv
    obtain ⟨_,v,hv,g4⟩ := g3.front
    rw [s8 _ _ rfl] at hv; cases hv
    obtain ⟨_,v,hv,g5⟩ := g4.front
    rw [s11 _ _ rfl] at hv; cases hv
    obtain ⟨_,v,hv,g6⟩ := g5.front
    rw [s15 _ _ rfl] at hv; cases hv
    obtain ⟨p7,v,hv,g7⟩ := g6.front
    rw [s17 _ _ p7.symm] at hv; cases hv
    rw [← g7.empty]
    simp [initS,setReg,w]
    rw [write_out (by unfold inside; omega),write_out (by unfold inside; omega),write_out (by unfold inside; omega)]
  rw [eq]
  constructor
  · change rwByte (fill ram 640 n rc i)
    rw [fill_out _ _ _ _ _ (by unfold inside; omega)]
    simp [ram,show ¬i < 376 by omega,rwByte]
  intro q v hq
  by_cases qeq : q = ptr
  · subst q; simp [heap0,put] at hq; subst v; change ¬(640 ≤ i ∧ i < 656); omega
  · simp [heap0,put,emptyH,qeq] at hq

theorem pre_ok (mode : Option Failure) (rc : Nat) (lo : 1 ≤ rc) (hi : rc < 2^31) :
    ∃ t r, Path (env mode) linked (initS (B+1) rc) pre57 t ∧ t.pc = 57 ∧ t.r 7 = ptr ∧
      t.r 6 = 3 ∧ t.heap = heap0 (B+1) rc ∧ t.log = [.call lean_nat_big_eq [ptr,1] (some 0)] ∧
      (env mode).invoke lean_nat_big_sub t = .ok r ∧ r.reg 0 = newPtr ∧
      r.heap = put (heap0 (B+1) rc) newPtr (some (cell B 1)) ∧ Keep t.r r.reg := by
  obtain ⟨t,p,pc,r7,r6,h,l,av⟩ := reach57 mode (B+1) rc (by omega) (by decide) lo hi
  refine ⟨t,⟨setReg t.r 0 newPtr,false,fill t.mem newPtr.toNat B 1,put t.heap newPtr (some (cell B 1))⟩,p,pc,r7,r6,h,l,?_,rfl,by rw [← h],keep0 _ _⟩
  have hc : t.heap (t.r 7) = some (cell (B+1) rc) := by rw [h,r7]; rfl
  simp only [env,hc,answer,cell,Nat.add_sub_cancel,Nat.lt_irrefl,ite_false,av,true_and,ite_true]
end Joined61

-- Successful allocation and late failure
namespace Joined61
open Sym
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {d : World} {e : RuntimeEnv} {s t u o : State} {xs ys : List Nat} {frame : Store} {n m : Nat} {c : Cell}

theorem same_path (a : Path e linked s xs t) (b : Path e linked s xs u) : t = u := by
  induction xs generalizing s with
  | nil => exact a.empty.symm.trans b.empty
  | cons x xs ih =>
    obtain ⟨_,v,h,g⟩ := a.front
    obtain ⟨_,w,k,l⟩ := b.front
    obtain rfl := StepOutcome.more.inj (h.symm.trans k)
    exact ih g l

theorem mid_ok (laws : RuntimeLaws e d) (b : Base d frame o s) (pc : s.pc = 32) (hc : s.heap (s.r 14) = some c)
    (rel : release s.heap (s.r 14) = frame) (orig : c.rc = 1 ∨ s.r 14 = o.r 7) (cv : c.value = m+1)
    (ok : ∀ a, Path e linked s frontPC a → Permitted d lean_nat_big_sub a c → ∃ r, e.invoke lean_nat_big_sub a = .ok r) :
    ∃ t, Seg e d o s (midPC c.rc) t ∧ Base d frame o t ∧ t.pc = (if m < B then 156 else 84) ∧
      t.r 15 = predPtr e m ∧ t.r 3 = s.r 3 ∧ t.log = s.log ++ midLog (s.r 14) (predPtr e m) c.rc ∧
      Own frame t.heap (t.r 15) m ∧ (B ≤ m → ∃ v, t.heap (t.r 15) = some v ∧ v.value = m ∧ v.rc = 1) := by
  obtain ⟨a,pa,ba,per,ha,_,a14,a3,la⟩ := front_run laws b pc hc
  obtain ⟨ap,arg,a6⟩ := per.2.2.1
  obtain ⟨r,he⟩ := ok a pa.1 per
  have l := (laws _ _ _ per).2; rw [he] at l
  change SuccessLaw e d lean_nat_big_sub a c r at l
  have ar : release a.heap (a.r 14) = frame := by rw [ha,a14,rel]
  let v := after a lean_nat_big_sub r
  have bv := fresh_base ba per ar l
  have pv : Seg e d o a [57] v := by have z := call_seg ba.sf per he; rw [ap] at z; exact z
  obtain ⟨k,_,_,_,ptr,fr⟩ := l
  rw [cv,Nat.add_sub_cancel] at ptr fr
  have v14 : v.r 14 = s.r 14 := (k 14 (by decide)).trans a14
  have v3 : v.r 3 = s.r 3 := (k 3 (by decide)).trans a3
  have v0 : v.r 0 = predPtr e m := ptr
  obtain ⟨hp,own,fresh⟩ := fresh_release (p := a.r 14) (by rw [ha,a14]; exact hc) ar fr
  have hp' : v.heap (v.r 14) = some c := by rw [v14,← a14]; exact hp
  have vp : v.pc = 62 := by simp [v,after,ap]
  obtain ⟨w,pw,bw,wp,wr,w14,w15,w3,hw,lw⟩ := load_rc (e := e) bv vp hp'
  have wh : w.heap (w.r 14) = some c := by rw [hw,w14]; exact hp'
  have pr := protect (o := o) b.mi hc rel orig
  rw [← v14,← w14] at pr
  obtain ⟨z,pz,bz,zp,hz,z15,z3,lz⟩ := release_run laws bw wh pr wp wr
  rw [hw,w14,v14,← a14] at hz
  rw [w15] at z15
  have zo : Own frame z.heap (z.r 15) m := by rw [hz,z15]; exact own
  have zf : B ≤ m → ∃ v, z.heap (z.r 15) = some v ∧ v.value = m ∧ v.rc = 1 := by rw [hz,z15]; exact fresh
  have bit : ((z.r 15 &&& 1) == 0) = decide (¬m < B) := by
    unfold Own at zo; split at zo
    next lt => rw [zo.1,tagbit m lt]; simp [lt]
    next ge => obtain ⟨⟨u,hu,_⟩,_⟩ := zo; rw [evenbit _ (bz.mi.2.2.2.2.2.2 _ _ hu).2.1]; simp [ge]
  have x := plain (o := o) bz.mi (s78 e z zp) (by rw [zp]; unfold Plain; decide)
  have y := x.cat (plain bz.mi (s82 e _ rfl) (show Plain 82 by unfold Plain; decide))
  rw [zp] at y
  refine ⟨_,(((pa.cat pv).cat pw).cat pz).cat y,bz.same rfl rfl rfl rfl rfl rfl,?_,z15.trans v0,
    z3.trans (w3.trans v3),?_,zo,zf⟩
  · change (if (!((z.r 15 &&& 1) == 0)) then 156 else 84) = _
    rw [bit]; by_cases lt : m < B <;> simp [lt]
  · change z.log = _
    rw [lz,lw,w14,v14]
    change (a.log ++ [Event.call lean_nat_big_sub [a.r 7,a.r 6] (some (r.reg 0))]) ++ _ = _
    rw [la,arg,a14,a6,ptr]; simp [midLog]

def fr0 (n rc : Nat) := release (heap0 n rc) ptr
def firstPC (rc : Nat) := pro ++ [17] ++ midPC rc ++ bigPC
theorem first_ok (mode : Option Failure) (rc : Nat) (lo : 1 ≤ rc) (hi : rc < 2^31) :
    ∃ s, Seg (env mode) world (initS (B+1) rc) (initS (B+1) rc) (firstPC rc) s ∧
      Base world (fr0 (B+1) rc) (initS (B+1) rc) s ∧ s.pc = 32 ∧ s.r 14 = newPtr ∧
      s.log = iteration ptr newPtr rc B ∧ Own (fr0 (B+1) rc) s.heap newPtr B ∧
      ∃ v, s.heap newPtr = some v ∧ v.value = B ∧ v.rc = 1 := by
  have init := init_heap (B+1) rc (by omega) (by decide) lo hi
  obtain ⟨s,c,a,b,pc,r14,_,h,l,hc,rel,cv,_⟩ := heap_entry (env mode) init (by omega)
  have ce : c = cell (B+1) rc := by
    rw [h,r14] at hc; exact Option.some.inj hc.symm
  subst c
  have ok : ∀ t, Path (env mode) linked s frontPC t → Permitted world lean_nat_big_sub t (cell (B+1) rc) →
      ∃ r, (env mode).invoke lean_nat_big_sub t = .ok r := by
    intro t p _
    obtain ⟨v,r,pv,_,_,_,_,_,hr,_⟩ := pre_ok mode rc lo hi
    rw [same_path (a.1.cat p) pv]; exact ⟨_,hr⟩
  obtain ⟨u,pu,bu,up,u15,_,lu,own,fresh⟩ := mid_ok (env_laws mode) b pc hc rel (.inr r14) cv ok
  rw [ite_eq_right (Nat.lt_irrefl B)] at up
  rw [predPtr,ite_eq_right (Nat.lt_irrefl B)] at u15
  obtain ⟨v,hv,vv,one⟩ := fresh (Nat.le_refl _)
  obtain ⟨t,pt,bt,tp,t14,_,ht,tl⟩ := big_run (env_laws mode) bu up hv
  have eq : u.r 15 = newPtr := u15
  refine ⟨t,(a.cat pu).cat pt,bt,tp,t14.trans eq,?_,?_,v,?_,vv,one⟩
  · rw [tl,lu,eq,vv,l,r14]; simp only [iteration,midLog,RelEvent,predPtr,Nat.lt_irrefl,ite_false]; rfl
  · rw [ht,← eq]; exact own
  · rw [ht,← eq]; exact hv

theorem late_proved : LateFailureWitness := by
  intro k
  have init := init_heap (B+1) 1 (by omega) (by decide) (by decide) (by decide)
  obtain ⟨s,a,b,pc,r14,l,own,v,hv,vv,_⟩ := first_ok (some k) 1 (by decide) (by decide)
  have hc : s.heap (s.r 14) = some v := by rw [r14,hv]
  obtain ⟨t,pt,_,per,ht,_,t14,_,lt⟩ := front_run (env_laws (some k)) b pc hc
  obtain ⟨tp,t7,t6⟩ := per.2.2.1
  have he : (env (some k)).invoke lean_nat_big_sub t = .error k := by
    have cell' := per.2.2.2
    simp only [env,cell',answer,vv,ite_eq_left (by decide : B-1 < B)]
  let u := {t with log := t.log ++ [Event.failed lean_nat_big_sub [newPtr,3] k]}
  have fail : step (env (some k)) linked t = .failed k u := by
    rw [sub_step _ _ tp,call,he]; simp only [args,t7,t6,t14,r14]; rfl
  have path := a.1.cat pt.1
  refine ⟨_,_,_,_,t,u,_,env_laws (some k),init,?_,path,?_,tp,?_,?_,?_,?_,fail,rfl,?_⟩
  · intro alloc; obtain ⟨r,hr⟩ := alloc t ⟨_,path⟩ tp; rw [he] at hr; contradiction
  · exact ⟨pro ++ [17] ++ midPC 1,[37,40,45,47,49,54],rfl⟩
  · exact (init.2.2.2.1.2.2.2.2.2.2 ptr (cell (B+1) 1) rfl).2.2.2.2.2.2.2.2.1
  · have rel := own
    rw [Own,ite_eq_right (Nat.lt_irrefl B)] at rel
    have eq := congrFun rel.2 ptr
    rw [release,hv] at eq
    change t.heap ptr = none
    rw [ht]; simpa [put,show ptr ≠ newPtr by decide +kernel,fr0,heap0,release,cell] using eq
  · rw [ht]; exact own
  · rw [lt,l,r14]; rfl
  · intro hl
    unfold StockAllowed PrivateReversible at hl
    have grow := path_log path
    have len : (t.log ++ [Event.failed lean_nat_big_sub [newPtr,3] k]).length = (initS (B+1) 1).log.length :=
      congrArg List.length hl
    simp only [List.length_append, List.length_cons, List.length_nil] at len
    omega
#print axioms late_proved
end Joined61

-- Concrete witnesses
namespace Joined61
open Sym
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {d : World} {e : RuntimeEnv} {s t u o : State} {xs ys : List Nat} {frame : Store} {n m : Nat} {c : Cell}

theorem final_mid (b : Base world frame o s) (pc : s.pc = 32) (hc : s.heap (s.r 14) = some c)
    (rel : release s.heap (s.r 14) = frame) (orig : c.rc = 1 ∨ s.r 14 = o.r 7) (cv : c.value = B) :
    ∃ t, Seg (env none) world o s (midPC c.rc) t ∧ Base world frame o t ∧ t.pc = 156 ∧ t.r 15 = w (limit-1) ∧ t.heap = frame := by
  have lt : B-1 < B := by decide
  have eq : c.value = B-1+1 := cv.trans (by decide)
  have ok : ∀ a, Path (env none) linked s frontPC a → Permitted world lean_nat_big_sub a c → ∃ r, (env none).invoke lean_nat_big_sub a = .ok r := by
    intro a _ per
    simp only [env,per.2.2.2,answer,cv,ite_eq_left lt]; exact ⟨_,rfl⟩
  obtain ⟨t,pt,bt,tp,_,_,_,own,_⟩ := mid_ok (env_laws none) b pc hc rel orig eq ok
  rw [ite_eq_left lt] at tp
  rw [Own,ite_eq_left lt] at own
  exact ⟨t,pt,bt,tp,own.1.trans (by decide +kernel),own.2⟩

theorem adequate_last (init : Initial world frame n o) (a : Seg (env none) world o o xs t)
    (b : Base world frame o t) (pc : t.pc = 156) (r : t.r 15 = w (limit-1)) : AdequateAlloc (env none) o := by
  obtain ⟨u,pu,_,up,u14,_⟩ := last_run (env none) b pc (r.trans (by decide +kernel))
  obtain ⟨v,pv,_,vp,_⟩ := body (env none) u up (B-1) (by decide) u14
  obtain ⟨_,_,end',_⟩ := finish (env none) v vp
  obtain ⟨ez,eu,ev,_,ed⟩ := end'
  have end2 : Ends (env none) o ((xs ++ lastPC ++ bodyPCs (B-1)) ++ (ez ++ [eu.pc])) (.returned _ _) :=
    ⟨_,eu,((a.1.cat pu.1).cat pv).cat ev,(List.append_assoc ..).symm,ed⟩
  exact adequate_of_end (env_laws none) init end2

def smallPC (rc : Nat) := pro ++ [17] ++ midPC rc
theorem handoff (n rc : Nat) (hn : n = B ∨ n = B+1) (lo : 1 ≤ rc) (hi : rc < 2^31) :
    ∃ t xs, Seg (env none) world (initS n rc) (initS n rc) xs t ∧ Base world (fr0 n rc) (initS n rc) t ∧
      t.pc = 156 ∧ t.r 15 = w (limit-1) ∧ t.heap = fr0 n rc ∧ (n = B → xs = smallPC rc) := by
  rcases hn with rfl | rfl
  · have init := init_heap B rc (by omega) (by decide) lo hi
    obtain ⟨s,c,a,b,pc,r14,_,h,_,hc,rel,cv,_⟩ := heap_entry (env none) init (by omega)
    have ce : c = cell B rc := by rw [h,r14] at hc; exact Option.some.inj hc.symm
    subst c
    obtain ⟨t,pt,bt,tp,r,ht⟩ := final_mid b pc hc rel (.inr r14) cv
    exact ⟨t,_,a.cat pt,bt,tp,r,ht,fun _ => rfl⟩
  · obtain ⟨s,a,b,pc,r14,_,own,v,hv,cv,one⟩ := first_ok none rc lo hi
    rw [Own,ite_eq_right (Nat.lt_irrefl B)] at own
    rw [← r14] at hv own
    obtain ⟨t,pt,bt,tp,r,ht⟩ := final_mid b pc hv own.2 (.inl one) cv
    exact ⟨t,_,a.cat pt,bt,tp,r,ht,by omega⟩

theorem count_tail : (bodyPCs (B-1)).count 32 = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro h; have bad := body_tail (B-1) 32 h; omega

theorem route_witness (n rc : Nat) (hn : n = B ∨ n = B+1) (hr : rc = 1 ∨ rc = 2) (route : Routes n rc xs) :
    Has (if rc = 1 then [71,107,109,111,114,119,78] else [71,73,75,78]) xs ∧
    (n = B+1 → xs.count 32 = 2 ∧ Has [82,84,87,92,95,99,102,105,32] xs) := by
  rw [Routes,ite_eq_right (by omega : ¬ n < B)] at route
  have hp : heapPCs n rc = midPC rc ++ (if n = B then lastPC else bigPC ++ midPC 1 ++ lastPC) := by
    rcases hn with rfl | rfl
    · rw [ite_eq_left rfl]; unfold heapPCs; rw [show B+1-B = 1 by omega,show B-B = 0 by omega]
      simp [List.range_succ,midPC,frontPC,RelPC,lastPC]
    · rw [heap_succ B (by omega),ite_eq_right (Nat.lt_irrefl B),ite_eq_right (by omega : B+1 ≠ B)]
      have h : heapPCs B 1 = midPC 1 ++ lastPC := by unfold heapPCs; rw [show B+1-B = 1 by omega,show B-B = 0 by omega]; rfl
      rw [h]; simp only [List.append_assoc]
  rw [hp] at route
  subst xs
  constructor
  · refine ⟨pro ++ [17] ++ frontPC ++ [57,62,65,68],[82] ++ (if n = B then lastPC else bigPC ++ midPC 1 ++ lastPC) ++ bodyPCs (B-1) ++ returnPCs,?_⟩
    rcases hr with rfl | rfl <;> simp [pro,midPC,frontPC,RelPC,List.append_assoc]
  intro eq; subst n
  rw [ite_eq_right (by omega : B+1 ≠ B)]
  constructor
  · simp only [List.count_append,count_tail]; rcases hr with rfl | rfl <;> decide +kernel
  · refine ⟨pro ++ [17] ++ frontPC ++ [57,62,65,68,71] ++ RelPC rc ++ [78],
      [37,40,45,47,49,54,57,62,65,68,71,107,109,111,114,119,78,82] ++ lastPC ++ bodyPCs (B-1) ++ returnPCs,?_⟩
    rcases hr with rfl | rfl <;> simp [pro,midPC,frontPC,RelPC,bigPC,List.append_assoc]

theorem heap_wit (n rc : Nat) (hn : n = B ∨ n = B+1) (hr : rc = 1 ∨ rc = 2) : HeapWitness (env none) world n rc := by
  have init := init_heap n rc (by omega) (by unfold B limit at *; omega) (by omega) (by omega)
  have hdr : (header (initS n rc).mem ((initS n rc).r 7)).toNat = rc := (init.2.2.2.1.2.2.2.2.2.2 ptr (cell n rc) rfl).2.2.2.2.2.2.2.2.1
  obtain ⟨u,_,a,b,pc,r,h,_⟩ := handoff n rc hn (by omega) (by omega)
  have alloc := adequate_last init a b pc r
  have corr := joined_proved.2 _ _ _ _ _ (env_laws none) init alloc
  obtain ⟨xs,t,ra,end'⟩ := corr.1
  have post := corr.2.1 _ _ _ end'
  have route := post.2.2.2.2.2.2.2.2.2.2
  change Routes n (header (initS n rc).mem ((initS n rc).r 7)).toNat xs at route
  rw [hdr] at route
  exact ⟨_,_,_,_,_,_,init,hdr,alloc,end',post,⟨_,a.1⟩,pc,r,h,route_witness n rc hn hr route⟩

theorem witnesses_proved : Witnesses := by
  refine ⟨_,_,env_laws none,tagged_wit _ (by decide),tagged_wit _ (by decide),tagged_wit _ (by decide),
    tagged_wit _ (by decide),tagged_wit _ (by decide),tagged_wit _ (by decide),
    heap_wit _ _ (.inl rfl) (.inl rfl),heap_wit _ _ (.inl rfl) (.inr rfl),
    heap_wit _ _ (.inr rfl) (.inl rfl),heap_wit _ _ (.inr rfl) (.inr rfl)⟩
#print axioms witnesses_proved
end Joined61

-- Instruction and linkage mutations
namespace Joined61
open Sym
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem identity_edit (p v : Nat) (hp : p < 376) (ne : code[p]? ≠ some v) :
    identityCheck (edit p v) = .bytes p := by
  have f : (List.range 376).find? (fun j => (edit p v).text[j]? != code[j]?) = some p := by
    apply List.find?_eq_some_iff_getElem.mpr
    refine ⟨?_,p,by simpa,by simp,?_⟩
    · simp [edit,tiling_proved.1,hp]
      intro h; exact ne (List.getElem?_eq_some_iff.mpr ⟨_,h.symm⟩)
    · intro j hj
      simp [edit,Nat.ne_of_gt hj]
  unfold identityCheck
  rw [f]

theorem slice_set (p j v k : Nat) :
    slice (code.set (p+j) v) p k = (slice code p k).set j v := by
  apply List.ext_getElem?
  intro i
  simp only [slice,List.getElem?_take,List.getElem?_drop,List.getElem?_set,List.length_take,List.length_drop]
  split <;> split <;> simp_all <;> first | omega | (split <;> simp_all <;> omega)

theorem digits (a b c d j v : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256)
    (hj : j < 4) (hv : v < 256) (ne : [a,b,c,d][j]? ≠ some v) :
    let l := [a,b,c,d]
    let x := le (l.set j v)
    x = (le l + ((limit+v-l[j]?.getD 0)*256^j)%2^32)%2^32 ∧ x ≠ le l ∧ x < 2^32 ∧ le l < 2^32 := by
  have casesj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases casesj with rfl | rfl | rfl | rfl <;> simp [le,limit] at ne ⊢ <;> omega

theorem rel_inj (p x y : Nat) (hx : x < 2^32) (hy : y < 2^32) (hne : x ≠ y) :
    rel p 32 x ≠ rel p 32 y := by
  unfold rel limit
  split <;> split <;> omega

theorem byte_proved : ByteMutationProp := by
  constructor
  · intro p hp j hj v hv ne
    have cert : ∀ q ∈ [40,57,87,114,369], q+5 ≤ 376 ∧ code[q]? = some 232 ∧
        (slice code (q+1) 4).length = 4 ∧ ∀ x ∈ slice code (q+1) 4, x < 256 := by decide +kernel
    obtain ⟨bd,op,len,small⟩ := cert p hp
    have get : (slice code (p+1) 4)[j]? = code[p+1+j]? := by simp [slice,hj]
    have dig : ∃ a b c d, slice code (p+1) 4 = [a,b,c,d] := by
      generalize slice code (p+1) 4 = l at len ⊢
      match l with
      | [a,b,c,d] => exact ⟨a,b,c,d,rfl⟩
      | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at len
    obtain ⟨a,b,c,d,eq⟩ := dig
    rw [eq] at get small
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at small
    obtain ⟨dx,nx,lx,ly⟩ := digits a b c d j v small.1 small.2.1 small.2.2.1 small.2.2.2 hj hv (by rw [get]; exact ne)
    have ident := identity_edit _ _ (by omega : p+1+j < 376) ne
    have ch : target (edit (p+1+j) v).text p ≠ target code p := by
      simp only [target,edit,slice_set,eq]
      exact rel_inj _ _ _ lx ly nx
    refine ⟨?_,ch,ident,fun _ => ?_⟩
    · have op' : (edit (p+1+j) v).text[p]? = some 232 := by
        simp [edit,show p+1+j ≠ p by omega,op]
      unfold decodeEdge
      simp only [op',Option.getD_some,ite_true]
      simp only [target,edit,slice_set,eq,← get,dx]
    · simp only [bindingCheck,ch,ne_eq,not_false_eq_true,ite_true]
  · intro v _ ne
    have op : code[369]? = some 232 := by decide +kernel
    refine ⟨?_,identity_edit 369 v (by decide) (by rw [op]; exact fun h => ne (Option.some.inj h.symm))⟩
    change slice (code.set (369+0) v) 369 5 = _
    rw [slice_set,show slice code 369 5 = [232,138,0,0,0] by decide +kernel]; rfl
#print axioms byte_proved

def EqAt (i l : Image) (p v : Nat) : Prop :=
  slice i.text p (width v) = slice l.text p (width v) ∧ decodeEdge i.text p = decodeEdge l.text p ∧
  i.text[p]? = l.text[p]? ∧ (p ∈ [40,57,87,114,369] → resolve i p = resolve l p)

theorem step_equal (i l : Image) (e : RuntimeEnv) (s : State) (v : Nat)
    (hv : listing.lookup s.pc = some v) (np : s.pc ≠ 47) (eq : EqAt i l s.pc v)
    (hc : ∀ a b, decodeEdge l.text s.pc = .call a b → s.pc ∈ [40,57,87,114,369]) :
    step e i s = step e l s := by
  obtain ⟨a,b,c,d⟩ := eq
  unfold step
  simp only [hv,np,false_and,a,b,c]
  cases he : decodeEdge l.text s.pc <;> try rfl
  rw [d (hc _ _ he)]

theorem inv_equal (e : RuntimeEnv) (s : State) (np : s.pc ≠ 47) : step e inverted s = step e linked s := by
  cases hv : listing.lookup s.pc with
  | none => unfold step; simp only [hv]
  | some v =>
    have cert : ∀ x ∈ listing, x.1 ≠ 47 →
        slice inverted.text x.1 (width x.2) = slice linked.text x.1 (width x.2) ∧
        decodeEdge inverted.text x.1 = decodeEdge linked.text x.1 ∧ inverted.text[x.1]? = linked.text[x.1]? ∧
        (x.1 ∈ [40,57,87,114,369] → resolve inverted x.1 = resolve linked x.1) ∧
        (x.1 ∉ [40,57,87,114,369] → linked.text[x.1]?.getD 0 ≠ 232) := by decide +kernel
    obtain ⟨a,b,c,d,f⟩ := cert (s.pc,v) (lookup_mem hv) np
    apply step_equal _ _ _ _ v hv np ⟨a,b,c,d⟩
    intro x y he
    apply Classical.byContradiction
    intro no
    have ne : linked.text[s.pc]?.getD 0 ≠ 232 := f no
    unfold decodeEdge at he
    simp only [ne,ite_false] at he
    split at he <;> try contradiction
    split at he <;> try contradiction
    split at he <;> try contradiction
    split at he <;> try contradiction
    split at he <;> contradiction

theorem inverted_path {e : RuntimeEnv} {s t : State} {xs : List Nat}
    (a : Path e linked s xs t) (h : 47 ∉ xs) : Path e inverted s xs t := by
  induction a with
  | refl => exact .refl
  | @snoc ys u v _ b ih =>
    simp at h
    exact (ih h.1).snoc ((inv_equal e u (Ne.symm h.2)).trans b)

theorem inverted_step (e : RuntimeEnv) (t : State) (h : t.pc = 47) (f : t.flag = true) :
    step e inverted t = .more {t with pc := 134} := by
  unfold step
  simp only [h,show dead 47 = false by decide, Bool.false_eq_true,ite_false,
    show listing.lookup 47 = some 0x7555 by decide +kernel,
    show slice inverted.text 47 2 = [116,85] by decide +kernel, true_and,not_true_eq_false,and_false,
    show decodeEdge inverted.text 47 = .fork 134 49 by decide +kernel,
    show inverted.text[47]? = some 116 by decide +kernel,f]
  rfl

theorem branch_of_progress (pr : ProgressProp) : BranchProp := by
  refine ⟨by unfold Plan; decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro e d frame n s t xs laws init a p fresh
  have f := ((pr e d frame n s laws init t ⟨xs,a⟩).2.2.2.1 p).1
  exact ⟨inverted_path a fresh,_,inverted_step e t p f,rfl,unsupported_proved e inverted _ rfl⟩
#print axioms branch_of_progress

theorem checked_error (e : RuntimeEnv) (i : Image) (s : State) (b d : Locus)
    (hb : bindingCheck i s.pc = b) (hd : domainCheck i s.pc = d) (nb : b ≠ .accept) (nd : d ≠ .accept) :
    invokeChecked e i true s = .error b ∧ invokeChecked e i false s = .error d := by
  unfold invokeChecked
  simp only [hb,hd,Bool.true_and,Bool.false_and,Bool.false_eq_true,ite_false,bne_iff_ne]
  rw [ite_eq_left nb]
  cases d <;> first | contradiction | exact ⟨rfl,rfl⟩

theorem second_call (e : RuntimeEnv) (s : State) (p : s.pc = 40) :
    invokeChecked e second true s = .ok (call e lean_nat_big_eq s) := by
  have aux (i : Image) (b : bindingCheck i s.pc = .accept) (d : domainCheck i s.pc = .accept)
      (r : resolve i s.pc = some lean_nat_big_eq) : invokeChecked e i true s = .ok (call e lean_nat_big_eq s) := by
    simp [invokeChecked,b,d,r]
  apply aux <;> rw [p] <;> decide +kernel

macro "secondPc" name:ident p:num v:num edge:term:max op:num "=>" out:term : command =>
  `(theorem $name (e : RuntimeEnv) (s : State) (h : s.pc = $p) :
      step e second s = .more ($out s) := by
    unfold step
    simp only [h, show dead $p = false by decide, Bool.false_eq_true, ite_false,
      show listing.lookup $p = some $v by decide +kernel,
      show slice second.text $p (width $v) = be (width $v) $v by decide +kernel,
      ne_eq, not_true_eq_false, false_and, show decodeEdge second.text $p = $edge by decide +kernel,
      show second.text[$p]? = some $op by decide +kernel, Option.some.injEq,
      ite_true, advance, show next $p = $p + width $v by decide +kernel] <;> rfl)
secondPc sec45 45 0x84c0 (.fall 47) 132 => (fun s : State => {s with pc := 47,flag := ((s.r 0).toNat % 256 == 0)})
secondPc sec47 47 0x7555 (.fork 134 49) 117 => (fun s : State => {s with pc := if !s.flag then 134 else 49})
secondPc sec49 49 0xbe03000000 (.fall 54) 190 => (fun s : State => {s with pc := 54,r := setReg s.r 6 3})
secondPc sec54 54 0x4c89f7 (.fall 57) 76 => (fun s : State => {s with pc := 57,r := setReg s.r 7 (s.r 14)})

theorem swap_of_progress (pr : ProgressProp) : SwapProp := by
  refine ⟨by decide +kernel,by decide +kernel,by unfold Plan; decide +kernel,by unfold Plan; decide +kernel,
    by unfold Plan; decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
  · simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
  intro e d frame n s t laws init reach p
  obtain ⟨x,y⟩ := checked_error e swapped t (.target 40) (.domain 40 lean_nat_big_eq lean_nat_big_sub)
    (by rw [p]; decide +kernel) (by rw [p]; decide +kernel) (by decide) (by decide)
  refine ⟨x,y,?_⟩
  obtain ⟨_,c,perm,_⟩ := (pr e d frame n s laws init t reach).2.2.2.2.1 lean_nat_big_eq (by rw [p]; decide)
  have law := (laws _ _ _ perm).2
  obtain ⟨mi,_,⟨_,arg,_⟩,cell⟩ := perm
  have big := (mi.2.2.2.2.2.2 _ _ cell).2.2.2.2.2.1
  cases hr : e.invoke lean_nat_big_eq t with
  | error k => rw [hr] at law; contradiction
  | ok r =>
    rw [hr] at law
    change SuccessLaw e d lean_nat_big_eq t c r at law
    have keep := law.1 14 (by decide)
    have zero : (r.reg 0).toNat % 256 = 0 := by
      have ne : c.value ≠ 0 := by unfold B at big; omega
      exact law.2.2.2.2.1.trans (ite_eq_right ne)
    let a : State := ⟨45,r.reg,r.flag,r.mem,r.heap,t.log ++ [.call lean_nat_big_eq (args lean_nat_big_eq t) (result lean_nat_big_eq r.reg)]⟩
    have ok : invokeChecked e second true t = .ok (.more a) := by rw [second_call e t p,call,hr]; simp only [p]; rfl
    have path := ((Path.refl (e := e) (i := second) (start := a)).snoc (sec45 e a rfl)).snoc (sec47 e _ rfl)
    have z : ((a.r 0).toNat % 256 == 0) = true := beq_iff_eq.mpr zero
    dsimp only at path
    rw [z] at path
    have path' := (path.snoc (sec49 e _ rfl)).snoc (sec54 e _ rfl)
    refine ⟨a,_,ok,path',rfl,rfl,keep.trans arg.symm,?_⟩
    apply checked_error
    · exact (by decide +kernel : bindingCheck second 57 = .target 57)
    · exact (by decide +kernel : domainCheck second 57 = .domain 57 lean_nat_big_sub lean_nat_big_eq)
    · decide
    · decide
#print axioms swap_of_progress
end Joined61

-- Checker kills and full contract
namespace Joined61
open Sym
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {d : World} {e : RuntimeEnv} {s t u o : State} {xs ys : List Nat} {frame : Store} {n m : Nat} {c : Cell}

theorem path_at (a : Path e linked s (xs ++ n::ys) t) : ∃ v, Path e linked s xs v ∧ v.pc = n := by
  induction xs generalizing s with
  | nil => exact ⟨s,.refl,a.front.1.symm⟩
  | cons p xs ih =>
    obtain ⟨rfl,v,h,g⟩ := a.front
    obtain ⟨w,pw,pc⟩ := ih g
    have q : Path e linked s [s.pc] v := Path.refl.snoc h
    exact ⟨_,q.cat pw,pc⟩

theorem path_suffix (a : Path e linked s (xs ++ ys) t) (b : Path e linked s xs u) : Path e linked u ys t := by
  induction xs generalizing s with
  | nil => obtain rfl := b.empty; exact a
  | cons x xs ih =>
    obtain ⟨_,v,h,g⟩ := a.front
    obtain ⟨_,w,k,l⟩ := b.front
    obtain rfl := StepOutcome.more.inj (h.symm.trans k)
    exact ih g l

theorem checker_proved : CheckerKillProp := by
  have init := init_heap B 2 (by omega) (by decide) (by decide) (by decide)
  obtain ⟨u,xs,a,b,pc,r,_,eq⟩ := handoff B 2 (.inl rfl) (by decide) (by decide)
  have alloc := adequate_last init a b pc r
  have path := a.1
  rw [eq rfl] at path
  obtain ⟨v,pv,vp⟩ := path_at (xs := pro ++ [17,32,37]) (n := 40) (ys := [45,47,49,54,57,62,65,68,71,73,75,78,82]) path
  obtain ⟨z,pz,zp⟩ := path_at (xs := pre57 ++ [57,62,65,68,71,73]) (n := 75) (ys := [78,82]) path
  obtain ⟨t,pt,_,_,_,_,lt,_⟩ := reach57 none B 2 (by omega) (by decide) (by decide) (by decide)
  have grow := path_log (path_suffix (ys := [57,62,65,68,71,73]) pz pt)
  rw [lt] at grow
  have nz : z.log.length ≠ 0 := by simp at grow; omega
  obtain ⟨x,y⟩ := checked_error (env none) swapped v (.target 40) (.domain 40 lean_nat_big_eq lean_nat_big_sub)
    (by rw [vp]; decide +kernel) (by rw [vp]; decide +kernel) (by decide) (by decide)
  refine ⟨_,_,_,_,v,z,u,env_laws none,init,alloc,⟨_,pv⟩,vp,by unfold Plan; decide +kernel,x,y,⟨_,pz⟩,zp,?_,⟨_,path⟩,pc,?_,rfl,rfl⟩
  · rw [s75 _ _ zp]; dsimp only [saveCount]
    refine ⟨_,_,rfl,rfl,?_,?_⟩ <;> simp [logCheck,zp,nz]
  · simp [handoffCheck,pc]

theorem swap_proved : SwapProp := swap_of_progress progress_proved
theorem branch_proved : BranchProp := branch_of_progress progress_proved
theorem mutation_proved : MutationProp := ⟨binding_proved,swap_proved,relocation_proved,byte_proved,branch_proved,checker_proved⟩
theorem freeze_prop_proved : FreezeProp := ⟨tiling_proved,edge_proved,unsupported_proved,progress_proved,joined_proved,
  failure_proved,late_proved,witnesses_proved,excluded_proved,mutation_proved⟩
#print axioms swap_proved
#print axioms branch_proved
#print axioms checker_proved
#print axioms mutation_proved
#print axioms freeze_prop_proved
end Joined61
