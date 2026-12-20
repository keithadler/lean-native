import Init

/-!
IR-07: versioned host/device buffers. `checkBufSchedule` is fail-closed:
stale reads, missing completion waits, early reuse, and stock fallback after
observable publication are rejected. A positive schedule copies host→device,
waits, runs a kernel, copies back, waits, releases, then publishes. Standard
axioms only.
-/

namespace IR07VersionedBuffers

inductive Location | host | device
  deriving DecidableEq, Repr

inductive BufOp
  | copy (src dst : Location) | kernelRead (loc : Location) | kernelWrite (loc : Location)
  | waitEvent | release | publish | fallbackToStock
  deriving DecidableEq, Repr

structure BufState where
  hostVer : Nat
  deviceVer : Nat
  pending : Nat
  readers : Nat
  published : Bool
  unwaitedDeviceWrite : Bool
  deriving DecidableEq, Repr

def initState : BufState :=
  { hostVer := 1, deviceVer := 0, pending := 0, readers := 0, published := false,
    unwaitedDeviceWrite := false }

inductive BufErr
  | staleInput | missingWait | earlyReuse | fallbackAfterPublish | unwaitedDeviceWrite
  deriving DecidableEq, Repr

def fresh (s : BufState) (loc : Location) : Bool :=
  match loc with
  | .host => decide (s.deviceVer ≤ s.hostVer)
  | .device => decide (s.hostVer ≤ s.deviceVer)

def step (s : BufState) : BufOp → Except BufErr BufState
  | .copy src dst =>
      if src == dst then .ok s
      else if src == .host && dst == .device then
        if fresh s src = false then .error .staleInput
        else .ok { s with deviceVer := s.hostVer, pending := s.pending + 1 }
      else if src == .device && dst == .host then
        if s.unwaitedDeviceWrite = true then .error .unwaitedDeviceWrite
        else if fresh s src = false then .error .staleInput
        else .ok { s with hostVer := s.deviceVer, pending := s.pending + 1 }
      else .ok s
  | .kernelRead loc =>
      if fresh s loc = false then .error .staleInput
      else if 0 < s.pending then .error .missingWait
      else .ok { s with readers := s.readers + 1 }
  | .kernelWrite loc =>
      if 0 < s.readers then .error .earlyReuse
      else if 0 < s.pending then .error .missingWait
      else if loc == .host then
        .ok { s with hostVer := s.hostVer + 1, deviceVer := 0, pending := s.pending + 1, unwaitedDeviceWrite := false }
      else
        .ok { s with deviceVer := s.deviceVer + 1, hostVer := 0, pending := s.pending + 1, unwaitedDeviceWrite := true }
  | .waitEvent =>
      if s.pending == 0 then .ok { s with unwaitedDeviceWrite := false }
      else .ok { s with pending := s.pending - 1, unwaitedDeviceWrite := decide (1 < s.pending) && s.unwaitedDeviceWrite }
  | .release =>
      if s.readers == 0 then .ok s else .ok { s with readers := s.readers - 1 }
  | .publish =>
      if 0 < s.pending then .error .missingWait else .ok { s with published := true }
  | .fallbackToStock =>
      if s.published = true then .error .fallbackAfterPublish else .ok s

def checkBufSchedule (s : BufState) : List BufOp → Except BufErr BufState
  | [] => .ok s
  | op :: rest =>
      match step s op with
      | .error e => .error e
      | .ok s' => checkBufSchedule s' rest

def goodSchedule : List BufOp :=
  [ .copy .host .device, .waitEvent, .kernelWrite .device, .waitEvent
  , .kernelRead .device, .copy .device .host, .waitEvent, .release, .publish ]

theorem step_preserves_published {s s' : BufState} {op : BufOp}
    (h : step s op = .ok s') (hp : s.published = true) : s'.published = true := by
  revert h
  cases op <;> intro h <;> simp only [step] at h <;>
    (repeat' split at h) <;> (first | cases h | exact absurd h (by decide)) <;>
    simp [hp]

theorem step_fallback_unpublished {s s' : BufState}
    (h : step s .fallbackToStock = .ok s') : s.published = false := by
  simp only [step] at h
  split at h
  · cases h
  · rename_i hp
    exact Bool.eq_false_of_ne_true hp

theorem checkBufSchedule_sound {s : BufState} {ops : List BufOp} {s' : BufState}
    (h : checkBufSchedule s ops = .ok s') :
    (∀ op, op ∈ ops → op = .fallbackToStock → s.published = false) ∧
    (s.published = true → s'.published = true) ∧
    (ops = [] → s' = s) := by
  induction ops generalizing s with
  | nil =>
      simp [checkBufSchedule] at h
      subst h
      exact And.intro (fun _ hm => nomatch hm) (And.intro (fun hp => hp) (fun _ => rfl))
  | cons op rest ih =>
      simp only [checkBufSchedule] at h
      cases hstep : step s op with
      | error e => simp [hstep] at h
      | ok s1 =>
          simp [hstep] at h
          have ih' := ih h
          refine And.intro ?noFallback (And.intro ?keepsPub (fun hc => nomatch hc))
          case noFallback =>
            intro op' hm hf
            cases hm with
            | head =>
                cases op with
                | fallbackToStock =>
                    exact step_fallback_unpublished hstep
                | copy src dst => cases hf
                | kernelRead loc => cases hf
                | kernelWrite loc => cases hf
                | waitEvent => cases hf
                | release => cases hf
                | publish => cases hf
            | tail _ hm =>
                by_cases hp : s.published = true
                · have hpub1 := step_preserves_published hstep hp
                  have hbad := ih'.1 op' hm hf
                  simp [hbad] at hpub1
                · exact Bool.eq_false_of_ne_true hp
          case keepsPub =>
            intro hp
            exact ih'.2.1 (step_preserves_published hstep hp)

private def s0 : BufState := initState
private def s1 : BufState :=
  { hostVer := 1, deviceVer := 1, pending := 1, readers := 0, published := false,
    unwaitedDeviceWrite := false }
private def s2 : BufState :=
  { hostVer := 1, deviceVer := 1, pending := 0, readers := 0, published := false,
    unwaitedDeviceWrite := false }
private def s3 : BufState :=
  { hostVer := 0, deviceVer := 2, pending := 1, readers := 0, published := false,
    unwaitedDeviceWrite := true }
private def s4 : BufState :=
  { hostVer := 0, deviceVer := 2, pending := 0, readers := 0, published := false,
    unwaitedDeviceWrite := false }
private def s5 : BufState :=
  { hostVer := 0, deviceVer := 2, pending := 0, readers := 1, published := false,
    unwaitedDeviceWrite := false }
private def s6 : BufState :=
  { hostVer := 2, deviceVer := 2, pending := 1, readers := 1, published := false,
    unwaitedDeviceWrite := false }
private def s7 : BufState :=
  { hostVer := 2, deviceVer := 2, pending := 0, readers := 1, published := false,
    unwaitedDeviceWrite := false }
private def s8 : BufState :=
  { hostVer := 2, deviceVer := 2, pending := 0, readers := 0, published := false,
    unwaitedDeviceWrite := false }
private def s9 : BufState :=
  { hostVer := 2, deviceVer := 2, pending := 0, readers := 0, published := true,
    unwaitedDeviceWrite := false }

private theorem step_copy : step s0 (.copy .host .device) = .ok s1 := rfl
private theorem step_w1 : step s1 .waitEvent = .ok s2 := rfl
private theorem step_kw : step s2 (.kernelWrite .device) = .ok s3 := rfl
private theorem step_w2 : step s3 .waitEvent = .ok s4 := rfl
private theorem step_kr : step s4 (.kernelRead .device) = .ok s5 := rfl
private theorem step_back : step s5 (.copy .device .host) = .ok s6 := rfl
private theorem step_w3 : step s6 .waitEvent = .ok s7 := rfl
private theorem step_rel : step s7 .release = .ok s8 := rfl
private theorem step_pub : step s8 .publish = .ok s9 := rfl

private theorem check_cons {s next : BufState} {op : BufOp} {rest : List BufOp} {r : Except BufErr BufState}
    (hop : step s op = .ok next) (hrest : checkBufSchedule next rest = r) :
    checkBufSchedule s (op :: rest) = r := by
  simp [checkBufSchedule, hop, hrest]

theorem positive_host_device_roundtrip :
    checkBufSchedule initState goodSchedule = .ok s9 := by
  unfold goodSchedule
  exact check_cons step_copy (check_cons step_w1 (check_cons step_kw
    (check_cons step_w2 (check_cons step_kr (check_cons step_back
      (check_cons step_w3 (check_cons step_rel (check_cons step_pub rfl))))))))

def staleOps : List BufOp := [.kernelRead .device]

theorem negative_staleInput :
    checkBufSchedule initState staleOps = .error .staleInput := rfl

def missingWaitOps : List BufOp := [.copy .host .device, .kernelRead .device]

theorem negative_missingWait :
    checkBufSchedule initState missingWaitOps = .error .missingWait := rfl

def earlyReuseOps : List BufOp :=
  [.copy .host .device, .waitEvent, .kernelRead .device, .kernelWrite .device]

theorem negative_earlyReuse :
    checkBufSchedule initState earlyReuseOps = .error .earlyReuse := rfl

def fallbackOps : List BufOp := goodSchedule ++ [.fallbackToStock]

private theorem step_fb : step s9 .fallbackToStock = .error .fallbackAfterPublish := rfl

def unwaitedD2H : List BufOp :=
  [.copy .host .device, .waitEvent, .kernelWrite .device, .copy .device .host]

theorem negative_unwaited_device_write_d2h :
    checkBufSchedule initState unwaitedD2H = .error .unwaitedDeviceWrite := by
  unfold unwaitedD2H
  exact check_cons step_copy (check_cons step_w1 (check_cons step_kw
    (by simp [checkBufSchedule, step, s3])))

def staleH2DOps : List BufOp :=
  [.copy .host .device, .waitEvent, .kernelWrite .device, .waitEvent,
   .copy .host .device, .waitEvent, .publish]

theorem negative_stale_h2d_after_device_write :
    checkBufSchedule initState staleH2DOps = .error .staleInput := by
  unfold staleH2DOps
  exact check_cons step_copy (check_cons step_w1 (check_cons step_kw
    (check_cons step_w2 (by simp [checkBufSchedule, step, fresh, s4]))))

theorem negative_fallbackAfterPublish :
    checkBufSchedule initState fallbackOps = .error .fallbackAfterPublish := by
  unfold fallbackOps goodSchedule
  exact check_cons step_copy (check_cons step_w1 (check_cons step_kw
    (check_cons step_w2 (check_cons step_kr (check_cons step_back
      (check_cons step_w3 (check_cons step_rel (check_cons step_pub
        (by simp [checkBufSchedule, step_fb])))))))))

/-- info: 'IR07VersionedBuffers.checkBufSchedule_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms checkBufSchedule_sound
/-- info: 'IR07VersionedBuffers.step_preserves_published' depends on axioms: [propext] -/
#guard_msgs in #print axioms step_preserves_published
/-- info: 'IR07VersionedBuffers.positive_host_device_roundtrip' depends on axioms: [propext] -/
#guard_msgs in #print axioms positive_host_device_roundtrip
/-- info: 'IR07VersionedBuffers.negative_staleInput' does not depend on any axioms -/
#guard_msgs in #print axioms negative_staleInput
/-- info: 'IR07VersionedBuffers.negative_missingWait' does not depend on any axioms -/
#guard_msgs in #print axioms negative_missingWait
/-- info: 'IR07VersionedBuffers.negative_earlyReuse' does not depend on any axioms -/
#guard_msgs in #print axioms negative_earlyReuse
/-- info: 'IR07VersionedBuffers.negative_fallbackAfterPublish' depends on axioms: [propext] -/
#guard_msgs in #print axioms negative_fallbackAfterPublish
/-- info: 'IR07VersionedBuffers.negative_unwaited_device_write_d2h' depends on axioms: [propext] -/
#guard_msgs in #print axioms negative_unwaited_device_write_d2h
/-- info: 'IR07VersionedBuffers.negative_stale_h2d_after_device_write' depends on axioms: [propext] -/
#guard_msgs in #print axioms negative_stale_h2d_after_device_write

end IR07VersionedBuffers
