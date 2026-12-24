import LeanNative.Driver.InPlace
import LeanNative.Roadmap.Loop.Reason
import LeanNative.Roadmap.Loop.Into

namespace LeanNative.InPlace
open Loop KRules

def Rel (m : ByteArray) (i : Nat) (s t : St) : Prop :=
  s.vars = t.vars ∧ s.ok = t.ok ∧ (s.bufs.get 0).size = m.size ∧ (t.bufs.get 0).size = m.size ∧
  (∀ j, j < i → getB (s.bufs.get 0) j = getB (t.bufs.get 0) j) ∧
  (∀ j, i ≤ j → getB (t.bufs.get 0) j = getB m j)

variable {m : ByteArray} {i : Nat} {s t : St}
theorem Rel.set (h : Rel m i s t) (u : Var) (b : u.1.Val) : Rel m i (s.setVar u b) (t.setVar u b) :=
  ⟨by simp [St.setVar,h.1],h.2⟩
theorem Rel.need (h : Rel m i s t) (b : Bool) : Rel m i (s.need b) (t.need b) :=
  ⟨h.1,by simp [St.need,h.2.1],h.2.2⟩

theorem quiet_exec (inp : Nat → ByteArray) (c : Stmt) (hc : quiet c) (h : Rel m i s t) :
    Rel m i (c.exec inp s) (c.exec inp t) ∧
    ∀ x : Nat, x = 2 ∨ x = 3 → (c.exec inp s).vars.get (.i64,x) = s.vars.get (.i64,x) := by
  induction c generalizing s t with
  | skip => exact ⟨h,fun _ _ => rfl⟩
  | seq a b ha hb =>
    obtain ⟨ca,cb⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨r,e⟩ := ha ca h
    obtain ⟨r',e'⟩ := hb cb r
    exact ⟨r', fun x hx => (e' x hx).trans (e x hx)⟩
  | set w j e =>
    simp only [Stmt.exec,← h.1]; refine ⟨h.set ..,fun x hx => Env.get_set_ne _ _ ?_⟩
    simp [quiet] at hc; intro eq; cases eq; simp_all
  | vset =>
    simp only [Stmt.exec,← h.1]; exact ⟨h.set ..,fun _ _ => Env.get_set_ne _ _ (by simp)⟩
  | load w j src off =>
    cases src with
    | priv => contradiction
    | inp u =>
      simp only [Stmt.exec,Src.get,← h.1]; refine ⟨(h.need _).set ..,fun x hx => Env.get_set_ne _ _ ?_⟩
      simp [quiet] at hc; intro eq; cases eq; simp_all
  | for_ x lo hi d body ih =>
    let f := fun j (a : St) => body.exec inp (a.setVar (.i64,x) (BitVec.ofNat 64 j))
    have go (k n j : Nat) {a b : St} (r : Rel m i a b) : Rel m i (loop f k n j a) (loop f k n j b) ∧
        ∀ y : Nat, y = 2 ∨ y = 3 → y ≠ x → (loop f k n j a).vars.get (.i64,y) = a.vars.get (.i64,y) := by
      induction n generalizing a b j with
      | zero => exact ⟨r,fun _ _ _ => rfl⟩
      | succ n rec =>
        obtain ⟨r',e⟩ := ih hc (r.set (.i64,x) (BitVec.ofNat 64 j))
        obtain ⟨r'',e'⟩ := rec (j+k) r'
        exact ⟨r'',fun y hy ne => (e' y hy ne).trans ((e y hy).trans (Env.get_set_ne _ _ (by simp [ne])))⟩
    simp only [Stmt.exec,← h.1]; constructor
    · exact (go _ _ _ (h.need _)).1.set ..
    · intro y hy; by_cases eq : y = x
      · subst y; simp [St.setVar,Env.get_set_same]
      · rw [St.setVar,Env.get_set_ne _ _ (by simp [eq])]; exact (go _ _ _ (h.need _)).2 y hy eq
  | _ => contradiction

theorem write_ext (a b : ByteArray) (o n v : Nat) (ha : o+n ≤ a.size) (hb : o+n ≤ b.size)
    (h : ∀ j, j < o → getB a j = getB b j) :
    ∀ j, j < o+n → getB (writeLE a o n v) j = getB (writeLE b o n v) j := by
  induction n generalizing a b o v with
  | zero => exact h
  | succ n ih =>
    rw [writeLE,writeLE,show o+n.succ = o+1+n by omega]
    apply ih <;> try simp only [size_setB]; omega
    intro j hj; rw [getB_setB _ _ _ _ (by omega),getB_setB _ _ _ _ (by omega)]
    split
    · rfl
    · exact h _ (by omega)

theorem writes (a b : ByteArray) (o n : Nat) (vs : List Nat) (ha : o+vs.length*n ≤ a.size)
    (hb : o+vs.length*n ≤ b.size) (h : ∀ j, j < o → getB a j = getB b j) :
    (∀ j, j < o+vs.length*n → getB (writeWords a o n vs) j = getB (writeWords b o n vs) j) ∧
    (∀ j, o+vs.length*n ≤ j → getB (writeWords b o n vs) j = getB b j) := by
  induction vs generalizing a b o with
  | nil => simp [writeWords]; exact h
  | cons v vs ih =>
    simp only [List.length_cons,Nat.succ_mul,writeWords] at *
    rw [show o+(vs.length*n+n) = o+n+vs.length*n by omega]
    obtain ⟨e,g⟩ := ih _ _ _ (by rw [size_writeLE];omega) (by rw [size_writeLE];omega)
      (write_ext a b o n v (by omega) (by omega) h)
    exact ⟨e,fun j hj => (g j hj).trans (getB_writeLE_out _ _ _ _ _ (by omega) (by omega))⟩

def Index (s : St) (i : Nat) := s.vars.get (.i64,3) = BitVec.ofNat 64 i
theorem address (j : Nat) (idx : Index s i) (bound : i+64*j < 2^64) :
    ((off j).eval s.vars).toNat = i+64*j := by
  have eq : (q 3).eval s.vars = BitVec.ofNat 64 i := idx
  change (((q 3).eval s.vars) + BitVec.ofNat Backend.TargetIR.IntWidth.i64.bits (64*j)).toNat = _
  rw [eq]; change (BitVec.ofNat 64 i + BitVec.ofNat 64 (64*j)).toNat = _
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]

theorem reads (inp ali : Nat → ByteArray) (orig : inp 2 = m) (live : (ali 2).size = m.size)
    (same : ∀ j, i ≤ j → getB (ali 2) j = getB m j) (j n : Nat) (bound : i+64*(j+n) < 2^64)
    (idx : Index s i) (h : Rel m i s t) :
    Rel m i ((chunks readChunk j n).exec inp s) ((chunks readChunk j n).exec ali t) ∧
    Index ((chunks readChunk j n).exec inp s) i := by
  induction n generalizing s t j with
  | zero => exact ⟨h,idx⟩
  | succ n ih =>
    rw [chunks,Stmt.exec,Stmt.exec]; apply ih _ (by omega)
    · unfold Index; simp only [readChunk,Stmt.exec,St.setVar,St.need,Env.get_set_ne _ _ (show (Ty.i64,3) ≠ (Ty.vec 16 .i32,80+j) by simp)]; exact idx
    · have eq (k : Fin 16) : readLE (ali 2) (i+64*j+k.val*4) 4 = readLE m (i+64*j+k.val*4) 4 :=
        readLE_congr fun _ _ => same _ (by omega)
      simp only [readChunk,Stmt.exec,Src.get,← h.1,address j idx (by omega),orig,live]
      have eq' (k : Fin 16) : readLE (ali 2) (i+64*j+k.val*Backend.TargetIR.IntWidth.i32.byteSize) Backend.TargetIR.IntWidth.i32.byteSize =
          readLE m (i+64*j+k.val*Backend.TargetIR.IntWidth.i32.byteSize) Backend.TargetIR.IntWidth.i32.byteSize := eq k
      simp only [eq']; exact (h.need _).set ..

theorem stores (inp ali : Nat → ByteArray) (j n : Nat) (bound : i+64*(j+n) ≤ m.size)
    (small : m.size < 2^63) (idx : Index s i) (h : Rel m (i+64*j) s t) :
    Rel m (i+64*(j+n)) ((chunks storeChunk j n).exec inp s) ((chunks storeChunk j n).exec ali t) := by
  induction n generalizing s t j with
  | zero => exact h
  | succ n ih =>
    rw [chunks,Stmt.exec,Stmt.exec,show j+n.succ = j+1+n by omega]
    have hs := h.2.2.1; have ht := h.2.2.2.1
    have safe : i+64*j+16*Backend.TargetIR.IntWidth.i32.byteSize ≤ m.size := by
      change i+64*j+16*4 ≤ _; omega
    have ok : laneOk 16 .i32 = true := by decide
    apply ih _ (by omega)
    · simp only [storeChunk,Stmt.exec,address j idx (by omega),hs,decide_eq_true safe,ok,Bool.and_self,ite_true]; exact idx
    simp only [storeChunk,Stmt.exec,← h.1,address j idx (by omega),hs,ht,decide_eq_true safe,ok,Bool.and_self,ite_true]
    generalize hv : List.map _ _ = vs
    have len : vs.length = 16 := by rw [← hv]; simp
    have pos := lt_of_get_size (bs := s.bufs) (b := 0) (by omega)
    have pos' := lt_of_get_size (bs := t.bufs) (b := 0) (by omega)
    have pair := writes (s.bufs.get 0) (t.bufs.get 0) (i+64*j) 4 vs (by omega) (by omega) h.2.2.2.2.1
    refine ⟨rfl,h.2.1,?_⟩
    simp only [get_modify _ _ _ _ pos,get_modify _ _ _ _ pos',ite_true,size_writeWords,hs,ht,true_and]
    exact ⟨fun k hk => pair.1 k (by omega),fun k hk => (pair.2 k (by omega)).trans (h.2.2.2.2.2 k (by omega))⟩

def step (inp : Nat → ByteArray) (work : Stmt) (i : Nat) (s : St) : St :=
  (batch work).exec inp (s.setVar (.i64,3) (BitVec.ofNat 64 i))

-- Re-read the current output buffer, not the original message, on every iteration.
def inplaceStep (inp : Nat → ByteArray) (work : Stmt) (i : Nat) (s : St) : St :=
  let t := work.exec inp (s.setVar (.i64,3) (BitVec.ofNat 64 i))
  let ali := fun j => if j = 2 then t.bufs.get 0 else inp j
  (chunks storeChunk 0 16).exec ali ((chunks readChunk 0 16).exec ali t)

theorem batches (inp : Nat → ByteArray) (orig : inp 2 = m) (work : Stmt) (hw : quiet work)
    (small : m.size < 2^63) (n : Nat) (bound : i+1024*n = m.size) (h : Rel m i s t) :
    Rel m m.size (loop (step inp work) 1024 n i s) (loop (inplaceStep inp work) 1024 n i t) := by
  induction n generalizing i s t with
  | zero => simp at bound; subst i; exact h
  | succ n ih =>
    rw [loop,loop]; apply ih (by omega)
    obtain ⟨r,e⟩ := quiet_exec inp work hw (h.set (.i64,3) (BitVec.ofNat 64 i))
    have idx : Index (work.exec inp (s.setVar (.i64,3) (BitVec.ofNat 64 i))) i :=
      (e 3 (.inr rfl)).trans (Env.get_set_same ..)
    let u := work.exec inp (t.setVar (.i64,3) (BitVec.ofNat 64 i))
    let ali := fun j => if j = 2 then u.bufs.get 0 else inp j
    obtain ⟨a,b⟩ := reads inp ali orig r.2.2.2.1 r.2.2.2.2.2 0 16 (by omega) idx r
    unfold step inplaceStep batch
    simp only [Stmt.exec]
    exact stores inp ali 0 16 (by omega) small b a

def args (key nonce msg : ByteArray) := [Arg.bytes key,.bytes nonce,.bytes msg]
def inplaceRun (pre work : Stmt) (key nonce msg : ByteArray) : Res :=
  let xs := args key nonce msg
  let inp := inputBuf xs
  let s := (program "" pre work).start xs
  let t := pre.exec inp { s with bufs := #[msg] }
  .buf ((loop (inplaceStep inp work) 1024 (msg.size/1024) 0 t).bufs.get 0)

theorem program_correct (name : String) (pre work : Stmt) (hp : quiet pre) (hw : quiet work)
    (key nonce msg : ByteArray) (small : msg.size < 2^63) (whole : msg.size % 1024 = 0) :
    inplaceRun pre work key nonce msg = (program name pre work).denote (args key nonce msg) := by
  let xs := args key nonce msg
  let inp := inputBuf xs
  let s := (program name pre work).start xs
  let t := {s with bufs := #[msg]}
  have count : (BitVec.ofNat 64 msg.size).toNat = msg.size := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have h : Rel msg 0 s t := by
    refine ⟨rfl,rfl,?_,rfl,fun _ h => by omega,fun _ _ => rfl⟩
    change (zeros (BitVec.ofNat 64 msg.size).toNat).size = msg.size
    rw [size_zeros,count]
  obtain ⟨r,e⟩ := quiet_exec inp pre hp h
  have length : ((q 2).eval (pre.exec inp s).vars).toNat = msg.size :=
    (congrArg (BitVec.toNat (w := 64)) (e 2 (.inl rfl))).trans count
  have result := batches inp (m := msg) rfl work hw small (msg.size/1024) (by omega) r
  have eq := ext_getB (result.2.2.1.trans result.2.2.2.1.symm)
    (fun j hj => result.2.2.2.2.1 j (by rw [result.2.2.1] at hj; exact hj))
  change _ = Res.buf (((Stmt.for_ 3 0 (q 2) 1024 (batch work)).exec inp (pre.exec inp s)).bufs.get 0)
  rw [Stmt.exec]; simp only [length,St.setVar]
  have tripEq : trip 0 msg.size 1024 = msg.size/1024 := by unfold trip; simp; omega
  have ok : decide (1024 ≠ (0:Nat) ∧ msg.size+1024 ≤ 2^64) = true := by simp; omega
  change _ = Res.buf ((loop (step inp work) 1024 (trip 0 msg.size 1024) 0
    ((pre.exec inp s).need (decide (1024 ≠ (0:Nat) ∧ msg.size+1024 ≤ 2^64)))).bufs.get 0)
  rw [tripEq,ok,show (pre.exec inp s).need true = pre.exec inp s by simp [St.need]]
  exact congrArg Res.buf eq.symm

def execute (k : K) (key nonce msg : ByteArray) : Res := match k.body with
  | .seq pre (.for_ _ _ _ _ (.seq work _)) => inplaceRun pre work key nonce msg
  | _ => k.denote (args key nonce msg)

theorem checked (k : K) (hc : check k) (key nonce msg : ByteArray) (small : msg.size < 2^63)
    (whole : msg.size % 1024 = 0) : execute k key nonce msg = k.denote (args key nonce msg) := by
  unfold execute; split
  · rename_i pre _ _ _ _ work _ e
    simp only [check,e,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨_,hp⟩,hw⟩,ps⟩,out⟩,body⟩ := hc
    have eq : k = program k.name pre work := by cases k; simp_all [program]
    exact (program_correct k.name pre work hp hw key nonce msg small whole).trans (congrArg (fun p : K => p.denote (args key nonce msg)) eq.symm)
  · rfl

#print axioms checked
end LeanNative.InPlace
