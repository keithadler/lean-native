import LeanNative.Driver.LifeAddress

namespace LeanNative.Life
open Loop KRules

def copyQ (a b : Q) := block [.load .i64 8 (.priv 1) a,.store .i64 1 b (q 8)]
def haloQ (p r len : Q) := block [
  .load .i64 8 (.priv 1) (p+8*(r+len-1)), .store .i64 1 (p+8*(r-1)) (q 8),
  .load .i64 8 (.priv 1) (p+8*r), .store .i64 1 (p+8*(r+len)) (q 8)]
def pad (n : Nat) (f : Nat → W) (i : Nat) := if i=0 then f (n-1) else if i=n+1 then f 0 else f (i-1)

theorem copy_exec (s : St) (inp : Nat → ByteArray) (a b : Q) (p q' : Nat)
    (ha : Fetch s a p 1) (hb : Fetch s b q' 1) :
    let t := (copyQ a b).exec inp s
    t.ok = s.ok ∧ Stable s t ∧ Span s t 1 q' 1 (fun _ => atW s 1 p) := by
  let t := takeW false s 8 p
  have f : Frame s t := take_frame false s 8 p (by decide)
  have e := ld_exec inp false 8 (.refl s) ha
  let post := fun r : St => r.ok = s.ok ∧ Stable s r ∧ Span s r 1 q' 1 (fun _ => atW s 1 p)
  change post ((Stmt.store .i64 1 b (q 8)).exec inp ((ld false 8 a).exec inp s))
  have lim := hb.2
  rw [e,exec_store (i := q') (hb.1 t f.stable) (by change q'*8+8 ≤ (s.bufs.get 1).size;omega)]
  have eq : (q 8).eval (takeW false s 8 p).vars = atW s 1 p := setVar_same ..
  rw [eq]; exact ⟨rfl,f.stable,(span_one s 1 q' _ lim).copy rfl⟩

set_option maxHeartbeats 1000000 in
theorem halo_exec (s : St) (inp : Nat → ByteArray) (base row len : Q) (p r n : Nat) (f : Nat → W)
    (bp : Eval s base (p*8)) (br : Eval s row (r+1)) (bn : Eval s len n) (hn : 0 < n)
    (room : p+r+(n+2) ≤ (s.bufs.get 1).size/8) (lim : (s.bufs.get 1).size < 2^64)
    (data : Has s 1 (p+r+1) n f) :
    let t := (haloQ base row len).exec inp s
    t.ok = s.ok ∧ Stable s t ∧ Span s t 1 (p+r) (n+2) (pad n f) := by
  let a := base+8*(row+len-1); let b := base+8*(row-1)
  let c := base+8*row; let d := base+8*(row+len)
  let t := (copyQ a b).exec inp s
  let u := (copyQ c d).exec inp t
  have last : Eval s (row+len) (r+1+n) := br.add bn (by omega)
  have ha : Addr s a (p+r+n) := by
    rw [show p+r+n=p+(r+1+n-1) by omega]; exact bp.addr (last.sub .one (by omega)) (by omega)
  have hb : Addr s b (p+r) := bp.addr (br.sub .one (by omega)) (by omega)
  obtain ⟨ok,st,l⟩ := copy_exec s inp a b (p+r+n) (p+r) ⟨ha,by omega⟩ ⟨hb,by omega⟩
  have sz : (t.bufs.get 1).size = (s.bufs.get 1).size := exec_size ..
  have hc : Addr t c (p+r+1) := by rw [Nat.add_assoc]; exact (bp.next st).addr (br.next st) (by omega)
  have hd : Addr t d (p+r+n+1) := by
    rw [show p+r+n+1=p+(r+1+n) by omega]; exact (bp.next st).addr (last.next st) (by omega)
  obtain ⟨ok',st',h⟩ := copy_exec t inp c d (p+r+1) (p+r+n+1) ⟨hc,by omega⟩ ⟨hd,by omega⟩
  change u.ok = s.ok ∧ Stable s u ∧ Span s u 1 (p+r) (n+2) (pad n f)
  refine ⟨ok'.trans ok,Stable.trans st st',?_,?_⟩
  · intro i hi; unfold pad; split
    · next e => subst i; rw [h.outside _ (by omega),l.inside 0 (by decide),show p+r+n=p+r+1+(n-1) by omega,data _ (by omega)]
    · split
      · next e => rw [show p+r+i=p+r+n+1+0 by omega,h.inside _ (by decide),l.outside _ (by omega)]; exact data 0 hn
      · rw [h.outside _ (by omega),l.outside _ (by omega),show p+r+i=p+r+1+(i-1) by omega,data _ (by omega)]
  · intro i hi; rw [h.outside _ (by omega),l.outside _ (by omega)]

#print axioms halo_exec
end LeanNative.Life
