import Arm64.Trusted.ISA
/-! Runs the model (fetchMem = permission check + decode, then execInstPure) on cases.txt; prints the final state. -/
open Arm64
def hexNib (c : UInt8) : UInt8 := if c < 58 then c - 48 else c - 87
def unhex (s : String) : ByteArray := Id.run do
  let b := s.toUTF8
  let mut r := ByteArray.emptyWithCapacity (b.size / 2)
  for i in [0:b.size / 2] do r := r.push (hexNib (b.get! (2*i)) * 16 + hexNib (b.get! (2*i+1)))
  return r
def hexB (b : UInt8) : String := let f (n : UInt8) : Char := Char.ofNat (if n < 10 then n.toNat + 48 else n.toNat + 87); String.ofList [f (b / 16), f (b % 16)]
def le (b : ByteArray) (o n : Nat) : Nat := (List.range n).foldr (fun i a => a * 256 + (b.get! (o + i)).toNat) 0
def leHex (v n : Nat) : String := String.join ((List.range n).map fun i => hexB (UInt8.ofNat (v / 256 ^ i % 256)))
def CODE := 0x400000
def DATA := 0x500000
def init (code data : ByteArray) (pc : Nat) : CpuState :=
  { regs := ⟨fun i => if i.toNat < 28 then BitVec.ofNat 64 (le data (8 * i.toNat) 8) else if i == 29#5 then BitVec.ofNat 64 DATA else 0⟩
    vregs := ⟨fun i => BitVec.ofNat 128 (le data (512 + 16 * i.toNat) 16)⟩
    sp := 0x700000#64, pc := BitVec.ofNat 64 pc, os := ()
    sve := { pregs := ⟨fun i => BitVec.ofNat 256 (le data (256 + 2 * i.toNat) 2)⟩ }
    mem := Mem.ofFn
      (fun a => let a := a.toNat
        if CODE ≤ a ∧ a < CODE + code.size then BitVec.ofNat 8 (code.get! (a - CODE)).toNat
        else if DATA ≤ a ∧ a < DATA + data.size then BitVec.ofNat 8 (data.get! (a - DATA)).toNat else 0)
      (fun a => let a := a.toNat
        if CODE ≤ a ∧ a < CODE + code.size then some Perm.rx else if DATA ≤ a ∧ a < DATA + 8192 then some Perm.rw else none) }
partial def run (stop fuel : Nat) (s : CpuState) : Except String CpuState :=
  if s.pc.toNat = stop then .ok s else if fuel = 0 then .error "fuel" else
  match ({} : CpuProgram).fetchMem s.mem s.pc with
  | none => .error s!"UNDECODABLE {(s.mem.read32 s.pc).toHex}"
  | some i =>
    let w := s.mem.read32 s.pc
    let s' := execInstPure i s
    match s'.status with
    | .Running => run stop (fuel - 1) s'
    | .Exception m => .error s!"EXCEPTION {m} at {w.toHex}"
    | _ => .error "halted"
def nzcv (p : PState) : Nat := (if p.n then 2^31 else 0) + (if p.z then 2^30 else 0) + (if p.c then 2^29 else 0) + (if p.v then 2^28 else 0)
def dump (s : CpuState) : String := Id.run do
  let mut o := ""
  for i in [0:28] do o := o ++ leHex (s.readReg64 (.gpr (BitVec.ofNat 5 i))).toNat 8
  o := o ++ "|" ++ leHex (nzcv s.pstate) 8 ++ leHex s.fpsr.toNat 8 ++ "|"
  for i in [0:16] do o := o ++ leHex (s.readPReg (BitVec.ofNat 4 i)).toNat 2
  o := o ++ "|"
  for i in [0:32] do o := o ++ leHex (s.readZReg (BitVec.ofNat 5 i)).toNat 16
  o := o ++ "|"
  for i in [0:1024] do o := o ++ leHex (s.mem.read8 (BitVec.ofNat 64 (DATA + 4096 + i))).toNat 1
  return o
def main (a : List String) : IO Unit := do
  for l in (← IO.FS.lines a.head!) do
    match (l.splitOn "|") with
    | [n, a, b, c, d] =>
      IO.println (n ++ "|" ++ match run b.toNat! 2000 (init (unhex c) (unhex d) a.toNat!) with | .ok s => dump s | .error e => e)
    | _ => pure ()
