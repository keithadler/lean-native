import ArmLower.Emit

/-!
# An encoder, not proved

It covers the instructions that `emit` makes. The checker decodes its words again, so a mistake here
can only make `compile` fail.
-/

namespace ArmLower

open Arm64 LeanNative.Loop.Mach

def encReg : Reg → BitVec 32
  | .gpr i => i.setWidth 32
  | _ => 31

/-- The usual fields `rm`, `rn`, `rd` over the fixed bits `w`. -/
def fields (w : BitVec 32) (rd rn rm : Reg) : BitVec 32 :=
  w ||| encReg rm <<< 16 ||| encReg rn <<< 5 ||| encReg rd

def encCond : CondCode → BitVec 32
  | .EQ => 0 | .NE => 1 | .CS => 2 | .CC => 3 | .MI => 4 | .PL => 5 | .VS => 6 | .VC => 7
  | .HI => 8 | .LS => 9 | .GE => 10 | .LT => 11 | .GT => 12 | .LE => 13 | .AL => 14 | .NV => 15

def encSize : MemWidth → Nat
  | .B8 => 0 | .H16 => 1 | .W32 => 2 | .X64 => 3

def encAddSub : AddSubOp → BitVec 32
  | .ADD => 0 | .ADDS => 0x20000000 | .SUB => 0x40000000 | .SUBS => 0x60000000

/-- A load or store: `opc` is 0 for stores and 1 for loads that extend by zeros. -/
def encMem (sz : MemWidth) (opc : BitVec 32) (rt : Reg) : AddrMode → Option (BitVec 32)
  | .Offset b o =>
    let imm := BitVec.ofNat 32 (o.toNat / 2 ^ encSize sz)
    some (fields (0x39000000 ||| BitVec.ofNat 32 (encSize sz) <<< 30 ||| opc <<< 22 ||| (imm &&& 0xfff) <<< 10)
      rt b (.gpr 0))
  | .RegOffset b i .UXTX 0 =>
    some (fields (0x38206800 ||| BitVec.ofNat 32 (encSize sz) <<< 30 ||| opc <<< 22) rt b i)
  | _ => none

/-- A vector instruction over the fixed bits `w`: bit 30 for 128 bits, bit 29, `rn` and `rd`. -/
def encVec (w : BitVec 32) (q u : Bool) (n d : BitVec 5) : BitVec 32 :=
  w ||| (if q then 0x40000000 else 0) ||| (if u then 0x20000000 else 0) ||| n.setWidth 32 <<< 5 ||| d.setWidth 32

/-- A load or store of 16 bytes. -/
def encQuad (load : Bool) (t : BitVec 5) : AddrMode → Option (BitVec 32)
  | .Offset b o => some (fields ((if load then 0x3dc00000 else 0x3d800000) |||
      (BitVec.ofNat 32 (o.toNat / 16) &&& 0xfff) <<< 10) (.gpr t) b (.gpr 0))
  | .RegOffset b i .UXTX 0 => some (fields (if load then 0x3ce06800 else 0x3ca06800) (.gpr t) b i)
  | _ => none

/-- The field of the lane size. -/
def encElem : SveElemSize → BitVec 32
  | .B8 => 0 | .H16 => 0x400000 | .S32 => 0x800000 | .D64 => 0xc00000

def encode : Arm64.Instr → Option (BitVec 32)
  | .addSubImm .W64 op d n c false =>
    some (fields (0x91000000 ||| encAddSub op ||| c.setWidth 32 <<< 10) d n (.gpr 0))
  | .addSubShift .W64 op d n m .LSL 0 => some (fields (0x8b000000 ||| encAddSub op) d n m)
  | .logicalShift .W64 op d n m .LSL 0 =>
    match op with
    | .AND => some (fields 0x8a000000 d n m)
    | .ORR => some (fields 0xaa000000 d n m)
    | .EOR => some (fields 0xca000000 d n m)
    | _ => none
  | .moveWide .W64 op d c hw =>
    let w : BitVec 32 := match op with | .MOVN => 0x92800000 | .MOVZ => 0xd2800000 | .MOVK => 0xf2800000
    some (w ||| BitVec.ofNat 32 (hw / 16) <<< 21 ||| c.setWidth 32 <<< 5 ||| encReg d)
  | .bitfield .W64 op d n r s =>
    let w : BitVec 32 := match op with | .SBFM => 0x93400000 | .BFM => 0xb3400000 | .UBFM => 0xd3400000
    some (fields (w ||| BitVec.ofNat 32 r <<< 16 ||| BitVec.ofNat 32 s <<< 10) d n (.gpr 0))
  | .dataProc2 .W64 op d n m =>
    let c : BitVec 32 := match op with
      | .UDIV => 2 | .SDIV => 3 | .LSLV => 8 | .LSRV => 9 | .ASRV => 10 | .RORV => 11
    some (fields (0x9ac00000 ||| c <<< 10) d n m)
  | .dataProc3 .W64 op d n m a =>
    match op with
    | .MADD => some (fields (0x9b000000 ||| encReg a <<< 10) d n m)
    | .MSUB => some (fields (0x9b008000 ||| encReg a <<< 10) d n m)
    | _ => none
  | .condSelect .W64 op d n m c =>
    match op with
    | .CSEL => some (fields (0x9a800000 ||| encCond c <<< 12) d n m)
    | .CSINC => some (fields (0x9a800400 ||| encCond c <<< 12) d n m)
    | _ => none
  | .ldr _ sz false t a => encMem sz 1 t a
  | .str sz t a => encMem sz 0 t a
  | .b o => some (0x14000000 ||| (o.extractLsb' 2 26).setWidth 32)
  | .bCond c o => some (0x54000000 ||| (o.extractLsb' 2 19).setWidth 32 <<< 5 ||| encCond c)
  | .ret n => some (0xd65f0000 ||| encReg n <<< 5)
  | .fmovGprVec q ty mode op n d => some (fields ((if q then 0x9e200000 else 0x1e200000) |||
      ty.setWidth 32 <<< 22 ||| mode.setWidth 32 <<< 19 ||| op.setWidth 32 <<< 16) (.gpr d) (.gpr n) (.gpr 0))
  | .simdTwoRegMisc q u sz op n d =>
    some (encVec (0x0e200800 ||| sz.setWidth 32 <<< 22 ||| op.setWidth 32 <<< 12) q u n d)
  | .simdAcrossLanes q u sz op n d =>
    some (encVec (0x0e300800 ||| sz.setWidth 32 <<< 22 ||| op.setWidth 32 <<< 12) q u n d)
  | .simdThreeSame q u sz m op n d =>
    some (encVec (0x0e200400 ||| sz.setWidth 32 <<< 22 ||| m.setWidth 32 <<< 16 ||| op.setWidth 32 <<< 11) q u n d)
  | .simdInsDup q u i j n d =>
    some (encVec (0x0e000400 ||| i.setWidth 32 <<< 16 ||| j.setWidth 32 <<< 11) q u n d)
  | .simdExt q m i n d => some (encVec (0x2e000000 ||| m.setWidth 32 <<< 16 ||| i.setWidth 32 <<< 11) q false n d)
  | .ldrSimd .Q128 t a => encQuad true t a
  | .strSimd .Q128 t a => encQuad false t a
  | .sve (.ptrue sz false p d) => some (0x2518e000 ||| encElem sz ||| p.setWidth 32 <<< 5 ||| d.setWidth 32)
  | .sve (.intCmpImm sz .ne g n i d) => some (0x25008010 ||| encElem sz ||| (i.setWidth 32 &&& 31) <<< 16 |||
      g.setWidth 32 <<< 10 ||| n.setWidth 32 <<< 5 ||| d.setWidth 32)
  | .sve (.compact wide g n d) => some ((if wide then 0x05e18000 else 0x05a18000) ||| g.setWidth 32 <<< 10 |||
      n.setWidth 32 <<< 5 ||| d.setWidth 32)
  | _ => none

def bytesOf (w : BitVec 32) : List (BitVec 8) :=
  [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]

end ArmLower
