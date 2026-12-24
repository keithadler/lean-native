import LeanNative.Driver.TailAlias

namespace LeanNative.InPlace
open Loop KRules

theorem all_batches {m : ByteArray} {i n : Nat} {s t : St} (inp : Nat → ByteArray) (orig : Prefix m (inp 2))
    (work : Stmt) (hw : quiet work) (small : n < 2^63) (size : m.size = n/64*64)
    (r : Nat) (count : r = (m.size-i+1023)/1024) (aligned : i%64=0) (bound : i ≤ m.size)
    (h : Rel m i s t) (len : Count s n) :
    Rel m m.size (loop (nextAll inp work false) 1024 r i s) (loop (nextAll inp work true) 1024 r i t) := by
  induction r generalizing i s t with
  | zero => rw [show i=m.size by omega] at h; exact h
  | succ r ih =>
    rw [loop,loop]
    by_cases full : i+1024 ≤ m.size
    · obtain ⟨a,b⟩ := next_rel inp orig work hw small size 16 (by decide) (by omega) (.inl rfl) h len
      exact ih (by omega) (by omega) (by omega) a b
    · have eq : i+64*((m.size-i)/64) = m.size := by omega
      have a := (next_rel inp orig work hw small size ((m.size-i)/64) (by omega) (by omega) (.inr eq) h len).1
      rw [eq] at a; rw [show r=0 by omega];exact a

def fullBytes (b : ByteArray) : ByteArray := ⟨b.data.extract 0 (b.size/64*64)⟩
theorem prefix_spec (b : ByteArray) : (fullBytes b).size = b.size/64*64 ∧ Prefix (fullBytes b) b := by
  have sz : (fullBytes b).size = b.size/64*64 := by
    change (b.data.extract 0 _).size = _; rw [Array.size_extract]; change min _ b.size - 0 = _;omega
  refine ⟨sz,by omega,?_⟩
  intro j hj; have h : j < b.size := by omega
  simp only [getB,dite_eq_left h,dite_eq_left hj]
  have h1 : j < b.data.size := h
  have h2 : j < (b.data.extract 0 (b.size/64*64)).size := hj
  change b.data[j]'h1 = (b.data.extract 0 (b.size/64*64))[j]'h2
  simp only [Array.getElem_extract,Nat.zero_add]

def runAll (pre work : Stmt) (key nonce msg : ByteArray) : Res :=
  let xs := args key nonce msg
  let inp := inputBuf xs
  let s := (allSizes "" pre work).start xs
  let t := pre.exec inp { s with bufs := #[fullBytes msg] }
  .buf ((loop (nextAll inp work true) 1024 ((msg.size/64*64+1023)/1024) 0 t).bufs.get 0)

theorem output_length {s : St} {n : Nat} (h : Count s n) (small : n < 2^63) : EvN s.vars blockBytes (n/64*64) :=
  ((EvN.lshr (k := 6) h (by decide)).shl (k := 6) (by decide) (by omega))

set_option maxHeartbeats 1500000 in
theorem all_correct (name : String) (pre work : Stmt) (hp : quiet pre) (hw : quiet work)
    (key nonce msg : ByteArray) (small : msg.size < 2^63) :
    runAll pre work key nonce msg = (allSizes name pre work).denote (args key nonce msg) := by
  let xs := args key nonce msg
  let inp := inputBuf xs
  let s := (allSizes name pre work).start xs
  let t := {s with bufs := #[fullBytes msg]}
  have count : Count s msg.size := by
    change (BitVec.ofNat 64 msg.size).toNat = _; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨size,orig⟩ := prefix_spec msg
  have h : Rel (fullBytes msg) 0 s t := by
    refine ⟨rfl,rfl,?_,rfl,fun _ h => by omega,fun _ _ => rfl⟩
    change (zeros (blockBytes.eval s.vars).toNat).size = _
    rw [size_zeros,size];exact output_length count small
  obtain ⟨r,e⟩ := quiet_exec inp pre hp h
  have len : Count (pre.exec inp s) msg.size := (congrArg BitVec.toNat (e 2 (.inl rfl))).trans count
  have result := all_batches inp (m := fullBytes msg) orig work hw small size ((msg.size/64*64+1023)/1024)
    (i := 0) (by rw [size,Nat.sub_zero]) rfl (by omega) r len
  have eq := ext_getB (result.2.2.1.trans result.2.2.2.1.symm)
    (fun j hj => result.2.2.2.2.1 j (by rw [result.2.2.1] at hj; exact hj))
  change _ = Res.buf (((Stmt.for_ 3 0 blockBytes 1024 (.seq work access)).exec inp (pre.exec inp s)).bufs.get 0)
  have length := output_length len small; unfold EvN at length
  rw [Stmt.exec]; simp only [length,St.setVar]
  let z := msg.size/64*64
  have tripEq : trip 0 z 1024 = (z+1023)/1024 := by unfold trip; simp
  have ok : decide (1024 ≠ (0:Nat) ∧ z+1024 ≤ 2^64) = true := by unfold z;simp; omega
  change _ = Res.buf ((loop (nextAll inp work false) 1024 (trip 0 z 1024) 0
    ((pre.exec inp s).need (decide (1024 ≠ (0:Nat) ∧ z+1024 ≤ 2^64)))).bufs.get 0)
  rw [tripEq,ok,show (pre.exec inp s).need true = pre.exec inp s by simp [St.need]]
  exact congrArg Res.buf eq.symm

def executeAll (k : K) (key nonce msg : ByteArray) : Res := match k.body with
  | .seq pre (.for_ _ _ _ _ (.seq work _)) => runAll pre work key nonce msg
  | _ => k.denote (args key nonce msg)

theorem checkedAll (k : K) (hc : checkAll k) (key nonce msg : ByteArray) (small : msg.size < 2^63) :
    executeAll k key nonce msg = k.denote (args key nonce msg) := by
  unfold executeAll; split
  · rename_i pre _ _ _ _ work _ e
    simp only [checkAll,e,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨_,hp⟩,hw⟩,ps⟩,out⟩,body⟩ := hc
    have eq : k = allSizes k.name pre work := by cases k; simp_all [allSizes]
    exact (all_correct k.name pre work hp hw key nonce msg small).trans (congrArg (fun p : K => p.denote (args key nonce msg)) eq.symm)
  · rfl

#print axioms checkedAll
end LeanNative.InPlace
