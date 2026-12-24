import LeanNative.Driver.LifeVector

namespace LeanNative.Life
open Loop KRules

def Addr (s : St) (a : Q) (p : Nat) := ∀ t, Stable s t → EvN t.vars a (p*8)
def Fetch (s : St) (a : Q) (p n : Nat) := Addr s a p ∧ p+n ≤ (s.bufs.get 1).size/8
structure Frame (s t : St) : Prop where
  stable : Stable s t
  ok : t.ok = s.ok
  mem : t.bufs = s.bufs
theorem Frame.refl (s : St) : Frame s s := ⟨fun _ _ => rfl,rfl,rfl⟩
theorem Frame.trans {s t u : St} (a : Frame s t) (b : Frame t u) : Frame s u :=
  ⟨Stable.trans a.stable b.stable,b.ok.trans a.ok,b.mem.trans a.mem⟩

def ld (v : Bool) (j : Nat) (a : Q) := if v then Stmt.vload 8 .i64 j (.priv 1) a else Stmt.load .i64 j (.priv 1) a
def takeW (v : Bool) (s : St) (j p : Nat) := if v then setV s j (loadV (s.bufs.get 1) p)
  else setR s j (word (s.bufs.get 1) p)
def width (v : Bool) := if v then 8 else 1
theorem take_frame (v : Bool) (s : St) (j p : Nat) (h : v = true ∨ 8 ≤ j) : Frame s (takeW v s j p) := by
  cases v
  · simp at h; exact ⟨fun i hi => setVar_ne _ _ (by simp;omega),rfl,rfl⟩
  · exact ⟨stable_set _ _ _,rfl,rfl⟩
theorem ld_exec {s t : St} (inp : Nat → ByteArray) (v : Bool) (j : Nat) {a : Q} {p : Nat}
    (h : Frame s t) (f : Fetch s a p (width v)) : (ld v j a).exec inp t = takeW v t j p := by
  have ha := f.1 t h.stable
  have hb := f.2; rw [← h.mem] at hb
  cases v
  · change p+1 ≤ _ at hb
    exact exec_load (w := .i64) (src := .priv 1) (i := p) ha (by change p*8+8 ≤ (t.bufs.get 1).size; omega)
  · exact vload_exec (src := .priv 1) (inp := inp) ha hb

def getRow (v o : Bool) (j : Nat) (src pos : Q) :=
  let get := fun i z => ld v (j+i) (src+8*z)
  if o then [get 0 pos] else [get 0 pos,get 1 (pos-1),get 2 (pos+1)]
def readRow (v o : Bool) (j p : Nat) (s : St) :=
  let a := takeW v s j p
  if o then a else takeW v (takeW v a (j+1) (p-1)) (j+2) (p+1)
structure RowOK (s : St) (v o : Bool) (src pos : Q) (p : Nat) : Prop where
  mid : Fetch s (src+8*pos) p (width v)
  left : o = false → Fetch s (src+8*(pos-1)) (p-1) (width v)
  right : o = false → Fetch s (src+8*(pos+1)) (p+1) (width v)

theorem row_exec {s t : St} (inp : Nat → ByteArray) {v o : Bool} (j : Nat) {src pos : Q} {p : Nat}
    (hj : v = true ∨ 8 ≤ j) (h : Frame s t) (f : RowOK s v o src pos p) :
    (block (getRow v o j src pos)).exec inp t = readRow v o j p t ∧ Frame s (readRow v o j p t) := by
  let a := takeW v t j p
  have ha : Frame s a := h.trans (take_frame _ _ _ _ hj)
  cases o
  · let b := takeW v a (j+1) (p-1)
    have hb : Frame s b := ha.trans (take_frame v a (j+1) (p-1) (hj.imp_right (by omega)))
    refine ⟨?_,hb.trans (take_frame v b (j+2) (p+1) (hj.imp_right (by omega)))⟩
    change (ld v (j+2) (src+8*(pos+1))).exec inp ((ld v (j+1) (src+8*(pos-1))).exec inp
      ((ld v j (src+8*pos)).exec inp t)) = _
    rw [ld_exec inp v j h f.mid,ld_exec inp v (j+1) ha (f.left rfl),ld_exec inp v (j+2) hb (f.right rfl)]
    rfl
  · exact ⟨ld_exec inp v j h f.mid,ha⟩

#print axioms row_exec
end LeanNative.Life
