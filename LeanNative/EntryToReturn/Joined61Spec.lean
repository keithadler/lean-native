import Std

/- Spec card: d6d1acea6f13703877feffacaa65260d00007124, linkcheck/cand
   9f72790c9665aa4cd7dc6c707917517454f163f314f103a5e0a2412426cf312c,
   l_runLoop at 0x2550. Matrix v3 §3.2 and v3.1 §2. Statement review only.
   TilingProp: extracted bytes and restricted instruction semantics. RuntimeLaws:
   external ABI, sequential ownership and concrete byte representation assumptions.
   JoinedCountdownProp includes ScalarLaw (decoded execution, no runtime premises).
   Zero: 0,2,4,5,8,11,15,121,124,127,129,353,356,357,359,361; RAX = input RSI.
   Routes fixes every PC through RET. Universal correctness awaits proof.
   Witnesses, FailureProp and MutationProp are obligations, not proof results.
   ELF extraction, loader, actual allocator and physical bignum layout are external.
   Only live flags are modeled; call/return through a resolved stub is atomic. -/
namespace Joined61

abbrev W := BitVec 64
abbrev Bytes := List Nat
def B : Nat := 2^63
def limit : Nat := 2^64
def w (n : Nat) : W := BitVec.ofNat 64 n
def box (n : Nat) := w (2*n+1)
def be (k v : Nat) : Bytes := (List.range k).reverse.map fun i => v / 256^i % 256
def le (b : Bytes) := b.foldr (fun x n => x + 256*n) 0
def slice (b : Bytes) (p k : Nat) := (b.drop p).take k
def code : Bytes := ([
  0x41574156534889f34989fe41f6c60175, 0x686666666666662e0f1f840000000000,
  0xbe010000004c89f7e80302000084c075, 0x55be030000004c89f7e8020200004989,
  0xc7418b0683f8027c22ffc841890641f6, 0xc70175484c89ffe8f40100004801d848,
  0xc1e0054831c34d89feebb585c074df4c, 0x89f7e889010000ebd549d1ee4d85f675,
  0x35e9db000000418b0683f8020f8cd800, 0x0000ffc8418906e9c500000049d1ef49,
  0x8d041f48c1e0054831c34d89fe4d85f6, 0x0f84ab0000004c89f04c89f74883e003,
  0x742766666666662e0f1f840000000000, 0x4889d94801fb48ffcf48c1e3054883c3,
  0xe04831cb48ffc875e74983fe04727248, 0x89f848f7d8488d4ffc49b8fdffffffff,
  0xffff074a8d14074a8d340748ffc64c01, 0xc74883c7024531c00f1f840000000000,
  0x4c8d0c1f4d01c149c1e1054931d94e8d, 0x14064d01ca49c1e2054d31ca4e8d0c02,
  0x4d01d149c1e1054d31d14a8d1c014c01, 0xcb48c1e3054c31cb4983c0fc4c39c075,
  0xbf4889d85b415e415fc385c074f34c89] : List Nat).flatMap (be 16) ++ be 8 0xf7e88a000000ebe9

-- Big-endian display literals, one per instruction, independently of code.
def listing : List (Nat × Nat) := [
  (0,0x4157), (2,0x4156), (4,0x53), (5,0x4889f3), (8,0x4989fe),
  (11,0x41f6c601), (15,0x7568), (17,0x6666666666662e0f1f840000000000), (32,0xbe01000000), (37,0x4c89f7),
  (40,0xe803020000), (45,0x84c0), (47,0x7555), (49,0xbe03000000), (54,0x4c89f7),
  (57,0xe802020000), (62,0x4989c7), (65,0x418b06), (68,0x83f802), (71,0x7c22),
  (73,0xffc8), (75,0x418906), (78,0x41f6c701), (82,0x7548), (84,0x4c89ff),
  (87,0xe8f4010000), (92,0x4801d8), (95,0x48c1e005), (99,0x4831c3), (102,0x4d89fe),
  (105,0xebb5), (107,0x85c0), (109,0x74df), (111,0x4c89f7), (114,0xe889010000),
  (119,0xebd5), (121,0x49d1ee), (124,0x4d85f6), (127,0x7535), (129,0xe9db000000),
  (134,0x418b06), (137,0x83f802), (140,0x0f8cd8000000), (146,0xffc8), (148,0x418906),
  (151,0xe9c5000000), (156,0x49d1ef), (159,0x498d041f), (163,0x48c1e005), (167,0x4831c3),
  (170,0x4d89fe), (173,0x4d85f6), (176,0x0f84ab000000), (182,0x4c89f0), (185,0x4c89f7),
  (188,0x4883e003), (192,0x7427), (194,0x66666666662e0f1f840000000000), (208,0x4889d9), (211,0x4801fb),
  (214,0x48ffcf), (217,0x48c1e305), (221,0x4883c3e0), (225,0x4831cb), (228,0x48ffc8),
  (231,0x75e7), (233,0x4983fe04), (237,0x7272), (239,0x4889f8), (242,0x48f7d8),
  (245,0x488d4ffc), (249,0x49b8fdffffffffffff07), (259,0x4a8d1407), (263,0x4a8d3407), (267,0x48ffc6),
  (270,0x4c01c7), (273,0x4883c702), (277,0x4531c0), (280,0x0f1f840000000000), (288,0x4c8d0c1f),
  (292,0x4d01c1), (295,0x49c1e105), (299,0x4931d9), (302,0x4e8d1406), (306,0x4d01ca),
  (309,0x49c1e205), (313,0x4d31ca), (316,0x4e8d0c02), (320,0x4d01d1), (323,0x49c1e105),
  (327,0x4d31d1), (330,0x4a8d1c01), (334,0x4c01cb), (337,0x48c1e305), (341,0x4c31cb),
  (344,0x4983c0fc), (348,0x4c39c0), (351,0x75bf), (353,0x4889d8), (356,0x5b),
  (357,0x415e), (359,0x415f), (361,0xc3), (362,0x85c0), (364,0x74f3),
  (366,0x4c89f7), (369,0xe88a000000), (374,0xebe9)]

def width (v : Nat) := v.log2 / 8 + 1
def next (pc : Nat) := pc + width ((listing.lookup pc).getD 0)
def rel (endPC bits d : Nat) : Nat := (endPC + limit + d - (if d < 2^(bits-1) then 0 else 2^bits)) % limit
def target (b : Bytes) (pc : Nat) := rel (pc+5) 32 (le (slice b (pc+1) 4))
inductive Edge where
  | fall (toPC : Nat) | fork (taken other : Nat) | jump (dest : Nat)
  | call (plt cont : Nat) | ret
  deriving DecidableEq
def edges : List (Nat × Edge) := [
  (15,.fork 121 17),(40,.call 560 45),(47,.fork 134 49),(57,.call 576 62),
  (71,.fork 107 73),(82,.fork 156 84),(87,.call 592 92),(105,.jump 32),
  (109,.fork 78 111),(114,.call 512 119),(119,.jump 78),(127,.fork 182 129),
  (129,.jump 353),(140,.fork 362 146),(151,.jump 353),(176,.fork 353 182),
  (192,.fork 233 194),(231,.fork 208 233),(237,.fork 353 239),(351,.fork 288 353),
  (361,.ret),(364,.fork 353 366),(369,.call 512 374),(374,.jump 353)]
def decodeEdge (b : Bytes) (p : Nat) : Edge :=
  let op := b[p]?.getD 0
  let short := rel (p+2) 8 (b[p+1]?.getD 0)
  if op = 0xe8 then .call (target b p) (p+5)
  else if op = 0xe9 then .jump (target b p)
  else if op = 0xeb then .jump short
  else if 0x70 ≤ op ∧ op < 0x80 then .fork short (p+2)
  else if op = 15 ∧ (b[p+1]?.getD 0) ∈ [132,133,140] then
    .fork (rel (p+6) 32 (le (slice b (p+2) 4))) (p+6)
  else if op = 195 then .ret else .fall (next p)
def dead (p : Nat) : Bool := (134 ≤ p && p < 156) || (362 ≤ p && p < 376)
def TilingProp : Prop :=
  code.length = 376 ∧ listing.flatMap (fun x => be (width x.2) x.2) = code ∧
  listing.map Prod.fst = ((listing.map (width ·.2)).scanl (· + ·) 0).dropLast
def EdgeProp : Prop :=
  slice code 17 15 = List.replicate 6 102 ++ [46,15,31,132,0,0,0,0,0] ∧
  (∀ p v, (p,v) ∈ listing → 1 ≤ width v ∧ width v ≤ 15 ∧
    slice code p (width v) = be (width v) v ∧
    decodeEdge code p = (edges.lookup p).getD (.fall (next p))) ∧
  (∀ p e, (p,e) ∈ edges → decodeEdge code p = e) ∧
  (∀ i, i < 376 → ∃ p, (listing.lookup p).isSome ∧ p ≤ i ∧ i < next p ∧
    ∀ q, (listing.lookup q).isSome → q ≤ i → i < next q → q = p)

inductive Sym where
  | lean_nat_big_eq | lean_nat_big_sub | lean_uint64_of_big_nat | lean_dec_ref_cold
  deriving DecidableEq
open Sym
structure Image where
  text : Bytes
  stubs : List (Nat × Bytes)
  rela : List (Nat × Sym)
def linked : Image := ⟨code,
  [(512,[255,37,170,35,0,0]),(560,[255,37,146,35,0,0]),
   (576,[255,37,138,35,0,0]),(592,[255,37,130,35,0,0])],
  [(0x4b00,lean_dec_ref_cold),(0x4b18,lean_nat_big_eq),
   (0x4b20,lean_nat_big_sub),(0x4b28,lean_uint64_of_big_nat)]⟩
def got (i : Image) (t : Nat) : Option Nat := do
  let [255,37,a,b,c,d] ← i.stubs.lookup t | none
  return rel (0x2550+t+6) 32 (le [a,b,c,d])
def resolve (i : Image) (p : Nat) := (got i (target i.text p)).bind (fun g => i.rela.lookup g)
def sites : List (Nat × Sym) := [(40,lean_nat_big_eq),(57,lean_nat_big_sub),
  (87,lean_uint64_of_big_nat),(114,lean_dec_ref_cold)]

structure Byte where
  val : BitVec 8
  rd : Bool
  wr : Bool
  exec : Bool
abbrev Mem := Nat → Byte
abbrev Reg := Nat → W
def read (m : Mem) (p k : Nat) := le ((List.range k).map fun i => (m (p+i)).val.toNat)
def write (m : Mem) (p k v : Nat) : Mem := fun a =>
  if p ≤ a ∧ a < p+k then {m a with val := BitVec.ofNat 8 (v / 256^(a-p))} else m a
def setReg (r : Reg) (i : Nat) (v : W) : Reg := fun j => if i = j then v else r j
structure Cell where
  value : Nat
  rc : Nat
  size : Nat
abbrev Store := W → Option Cell
def put (h : Store) (p : W) (v : Option Cell) : Store := fun a => if a = p then v else h a
def release (h : Store) (p : W) := match h p with
  | none => h
  | some c => put h p (if c.rc = 1 then none else some {c with rc := c.rc-1})
structure World where
  base : Nat
  sp : Nat
  caller : Nat → Prop
def inside (p k a : Nat) := p ≤ a ∧ a < p+k
def stack (d : World) := inside (d.sp-32) 40
def text (d : World) := inside d.base 376
def extent (p : W) (c : Cell) := inside p.toNat c.size
def header (m : Mem) (p : W) := BitVec.ofNat 32 (read m p.toNat 4)
def rwByte (b : Byte) : Prop := b.rd = true ∧ b.wr = true
def MemoryInv (d : World) (m : Mem) (h : Store) : Prop :=
  d.base + 376 ≤ limit ∧ 32 ≤ d.sp ∧ d.sp + 8 < limit ∧ d.sp % 16 = 8 ∧
  (∀ i, i < 376 → let b := m (d.base+i)
    b.rd = true ∧ b.exec = true ∧ b.wr = false ∧ code[i]? = some b.val.toNat) ∧
  (∀ a, stack d a → rwByte (m a) ∧ ¬ text d a ∧ ¬ d.caller a) ∧
  ∀ p c, h p = some c → p ≠ 0 ∧ p.toNat % 8 = 0 ∧ 16 ≤ c.size ∧ c.size % 8 = 0 ∧
    p.toNat+c.size ≤ limit ∧ B ≤ c.value ∧ 1 ≤ c.rc ∧ c.rc < 2^31 ∧
    (header m p).toNat = c.rc ∧ read m (p.toNat+8) (c.size-8) = c.value ∧
    ∀ a, extent p c a → rwByte (m a) ∧ ¬ stack d a ∧ ¬ text d a ∧ ¬ d.caller a ∧
      ∀ q e, h q = some e → q ≠ p → ¬ extent q e a
def Own (frame h : Store) (p : W) (n : Nat) : Prop :=
  if n < B then p = box n ∧ h = frame else
    (∃ c, h p = some c ∧ c.value = n) ∧ release h p = frame

inductive Failure where | allocation | abort
inductive Event where
  | call (sym : Sym) (args : List W) (result : Option W)
  | store (p : W) (rc : Nat)
  | failed (sym : Sym) (args : List W) (why : Failure)
structure State where
  pc : Nat
  r : Reg
  flag : Bool
  mem : Mem
  heap : Store
  log : List Event
inductive StepOutcome where
  | more (s : State) | returned (s : State) (ra : W)
  | failed (why : Failure) (s : State) | unsupported (s : State) | rejected (s : State)
structure Reply where
  reg : Reg
  flag : Bool
  mem : Mem
  heap : Store
structure RuntimeEnv where
  -- Address schedule for successful heap predecessors, indexed by value.
  addr : Nat → W
  invoke : Sym → State → Except Failure Reply
def predPtr (env : RuntimeEnv) (m : Nat) := if m < B then box m else env.addr m
def args (f : Sym) (s : State) := match f with
  | lean_nat_big_eq | lean_nat_big_sub => [s.r 7,s.r 6]
  | _ => [s.r 7]
def result (f : Sym) (r : Reg) : Option W := match f with
  | lean_nat_big_eq => some (w ((r 0).toNat % 256))
  | lean_dec_ref_cold => none
  | _ => some (r 0)
def call (e : RuntimeEnv) (f : Sym) (s : State) : StepOutcome :=
  match e.invoke f s with
  | .error k => .failed k {s with log := s.log ++ [.failed f (args f s) k]}
  | .ok t => .more ⟨s.pc+5,t.reg,t.flag,t.mem,t.heap,
      s.log ++ [.call f (args f s) (result f t.reg)]⟩
def CallStepRel (e : RuntimeEnv) (s : State) (o : StepOutcome) : Prop :=
  ∃ f, sites.lookup s.pc = some f ∧ resolve linked s.pc = some f ∧ call e f s = o
def ABI (f : Sym) (s : State) : Prop := match f with
  | lean_nat_big_eq => s.pc = 40 ∧ s.r 7 = s.r 14 ∧ s.r 6 = 1
  | lean_nat_big_sub => s.pc = 57 ∧ s.r 7 = s.r 14 ∧ s.r 6 = 3
  | lean_uint64_of_big_nat => s.pc = 87 ∧ s.r 7 = s.r 15
  | lean_dec_ref_cold => s.pc = 114 ∧ s.r 7 = s.r 14 ∧ (header s.mem (s.r 7)).toNat = 1
def Permitted (d : World) (f : Sym) (s : State) (c : Cell) : Prop :=
  MemoryInv d s.mem s.heap ∧ (s.r 4).toNat = d.sp-24 ∧ ABI f s ∧ s.heap (s.r 7) = some c
def Keep (r t : Reg) : Prop := ∀ j ∈ [3,4,5,12,13,14,15], t j = r j
def SameOutside (m m' : Mem) (area : Nat → Prop) : Prop := ∀ a, ¬ area a → m' a = m a
def Fresh (s : State) (t : Reply) (q : W) (m : Nat) : Prop :=
  if m < B then q = box m ∧ t.heap = s.heap ∧ t.mem = s.mem else
    ∃ c, c.value = m ∧ c.rc = 1 ∧ s.heap q = none ∧ t.heap = put s.heap q (some c) ∧
      SameOutside s.mem t.mem (extent q c)
def SuccessLaw (e : RuntimeEnv) (d : World) (f : Sym) (s : State) (c : Cell) (t : Reply) : Prop :=
  Keep s.r t.reg ∧ MemoryInv d t.mem t.heap ∧ (∀ a, stack d a → t.mem a = s.mem a) ∧
  (∀ a, d.caller a → t.mem a = s.mem a) ∧
  match f with
  | lean_nat_big_eq => (t.reg 0).toNat % 256 = (if c.value = 0 then 1 else 0) ∧
      t.mem = s.mem ∧ t.heap = s.heap
  | lean_nat_big_sub => t.reg 0 = predPtr e (c.value-1) ∧ Fresh s t (t.reg 0) (c.value-1)
  | lean_uint64_of_big_nat => t.reg 0 = w c.value ∧ t.mem = s.mem ∧ t.heap = s.heap ∧
      ∀ frame, Own frame s.heap (s.r 15) c.value → Own frame t.heap (t.reg 15) c.value
  | lean_dec_ref_cold => t.heap = release s.heap (s.r 7) ∧ SameOutside s.mem t.mem (extent (s.r 7) c)

-- A world is fixed per invocation; the runtime sees its allocation boundaries.
def RuntimeLaws (e : RuntimeEnv) (d : World) : Prop :=
  ∀ f s c, Permitted d f s c →
    (∃ o, CallStepRel e s o) ∧ match e.invoke f s with
    | .ok t => SuccessLaw e d f s c t
    | .error _ => f = lean_nat_big_sub

def advance (s : State) (r : Reg) := StepOutcome.more {s with pc := next s.pc, r := r}
def push (s : State) (j : Nat) :=
  let sp := s.r 4 - 8
  advance {s with mem := write s.mem sp.toNat 8 (s.r j).toNat} (setReg s.r 4 sp)
def pop (s : State) (j : Nat) :=
  let sp := s.r 4
  advance s (setReg (setReg s.r j (w (read s.mem sp.toNat 8))) 4 (sp+8))
def saveCount (s : State) (reset : Bool) : StepOutcome :=
  let p := s.r 14
  let v := (s.r 0).toNat % 2^32
  let h := put s.heap p ((s.heap p).map fun c => {c with rc := v})
  .more {s with pc := 78, heap := h, mem := write s.mem p.toNat 4 v, log :=
    (if reset then [] else s.log) ++ [.store p v]}

-- Restricted x86-64 decoder for scalar fall-through instructions. The caller
-- checks the exact slice and decodes Jcc/JMP/RET separately. Register numbers
-- follow ModRM + REX; LEA uses wrapping word arithmetic, not a memory load.
def scalarFall (s : State) (bytes : Bytes) : StepOutcome :=
  let r := s.r
  let mov := fun j x => advance s (setReg r j x)
  let dec := fun j => advance {s with flag := (r j == 1)} (setReg r j (r j-1))
  match bytes with
  | [0x4c,0x89,0xf0] => mov 0 (r 14)
  | [0x4c,0x89,0xf7] => mov 7 (r 14)
  | [0x48,0x83,0xe0,3] =>
    let v := r 0 &&& 3
    advance {s with flag := (v == 0)} (setReg r 0 v)
  | [102,102,102,102,102,46,15,31,132,0,0,0,0,0] | [15,31,132,0,0,0,0,0] => advance s r
  | [0x48,0x89,0xd9] => mov 1 (r 3)
  | [0x48,0x01,0xfb] => mov 3 (r 3+r 7)
  | [0x48,0xff,0xcf] => dec 7
  | [0x48,0xc1,0xe3,5] => mov 3 (r 3 <<< 5)
  | [0x48,0x83,0xc3,0xe0] => mov 3 (r 3-32)
  | [0x48,0x31,0xcb] => mov 3 (r 3 ^^^ r 1)
  | [0x48,0xff,0xc8] => dec 0
  | [0x49,0x83,0xfe,4] => advance {s with flag := decide (r 14 < 4)} r
  | [0x48,0x89,0xf8] => mov 0 (r 7)
  | [0x48,0xf7,0xd8] => mov 0 (-r 0)
  | [0x48,0x8d,0x4f,0xfc] => mov 1 (r 7-4)
  -- The high bias in the MOVABS immediate disappears under SHL 5.
  | [0x49,0xb8,a,b,c,d,e,f,g,h] => mov 8 (w (le [a,b,c,d,e,f,g,h]))
  | [0x4a,0x8d,0x14,7] => mov 2 (r 7+r 8)
  | [0x4a,0x8d,0x34,7] => mov 6 (r 7+r 8)
  | [0x48,0xff,0xc6] => mov 6 (r 6+1)
  | [0x4c,0x01,0xc7] => mov 7 (r 7+r 8)
  | [0x48,0x83,0xc7,2] => mov 7 (r 7+2)
  | [0x45,0x31,0xc0] => mov 8 0
  | [0x4c,0x8d,0x0c,0x1f] => mov 9 (r 7+r 3)
  | [0x4d,0x01,0xc1] => mov 9 (r 9+r 8)
  | [0x49,0xc1,0xe1,5] => mov 9 (r 9 <<< 5)
  | [0x49,0x31,0xd9] => mov 9 (r 9 ^^^ r 3)
  | [0x4e,0x8d,0x14,6] => mov 10 (r 6+r 8)
  | [0x4d,0x01,0xca] => mov 10 (r 10+r 9)
  | [0x49,0xc1,0xe2,5] => mov 10 (r 10 <<< 5)
  | [0x4d,0x31,0xca] => mov 10 (r 10 ^^^ r 9)
  | [0x4e,0x8d,0x0c,2] => mov 9 (r 2+r 8)
  | [0x4d,0x01,0xd1] => mov 9 (r 9+r 10)
  | [0x4d,0x31,0xd1] => mov 9 (r 9 ^^^ r 10)
  | [0x4a,0x8d,0x1c,1] => mov 3 (r 1+r 8)
  | [0x4c,0x01,0xcb] => mov 3 (r 3+r 9)
  | [0x4c,0x31,0xcb] => mov 3 (r 3 ^^^ r 9)
  | [0x49,0x83,0xc0,0xfc] => mov 8 (r 8-4)
  | [0x4c,0x39,0xc0] => advance {s with flag := (r 0 == r 8)} r
  | [0x48,0x89,0xd8] => mov 0 (r 3)
  | [0x5b] => pop s 3
  | [0x41,0x5e] => pop s 14
  | [0x41,0x5f] => pop s 15
  | _ => .rejected s

-- Restricted interpreter. flag is the predicate consumed by the next Jcc
-- (ZF for tests, signed less for JL and unsigned below for JB).
def step (e : RuntimeEnv) (i : Image) (s : State) : StepOutcome :=
  let p := s.pc
  let r := s.r
  let mov := fun j x => advance s (setReg r j x)
  let test := fun b => advance {s with flag := b} r
  let jump := fun q => StepOutcome.more {s with pc := q}
  if dead p then .unsupported s else
  match listing.lookup p with
  | none => .rejected s
  | some v =>
    if slice i.text p (width v) ≠ be (width v) v ∧
        ¬ (p = 47 ∧ slice i.text 47 2 = [0x74,0x55]) then .rejected s else
    match decodeEdge i.text p with
    | .call _ _ => match resolve i p with
      | some f => if sites.lookup p = some f then call e f s else .rejected s
      | none => .rejected s
    | .jump q => jump q
    | .fork q a =>
      let taken := if i.text[p]? = some 0x75 then !s.flag else s.flag
      jump (if taken then q else a)
    | .ret => .returned {s with r := setReg r 4 (r 4+8)} (w (read s.mem (r 4).toNat 8))
    | .fall _ => if 182 ≤ p then scalarFall s (slice i.text p (width v)) else match p with
      | 0 => push s 15
      | 2 => push s 14
      | 4 => push s 3
      | 5 => mov 3 (r 6)
      | 8 => mov 14 (r 7)
      | 11 => test ((r 14 &&& 1) == 0)
      | 17 => advance s r
      | 32 => mov 6 1
      | 37 | 54 | 111 => mov 7 (r 14)
      | 45 => test ((r 0).toNat % 256 == 0)
      | 49 => mov 6 3
      | 62 => mov 15 (r 0)
      | 65 => mov 0 (w (header s.mem (r 14)).toNat)
      | 68 => test (decide (((r 0).truncate 32).toInt < 2))
      | 73 => mov 0 (w (((r 0).truncate 32)-1).toNat)
      | 75 => saveCount s false
      | 78 => test ((r 15 &&& 1) == 0)
      | 84 => mov 7 (r 15)
      | 92 => mov 0 (r 0+r 3)
      | 95 | 163 => mov 0 (r 0 <<< 5)
      | 99 | 167 => mov 3 (r 3 ^^^ r 0)
      | 102 | 170 => mov 14 (r 15)
      | 107 => test ((r 0).toNat % 2^32 == 0)
      | 121 => mov 14 (r 14 >>> 1)
      | 124 | 173 => test (r 14 == 0)
      | 156 => mov 15 (r 15 >>> 1)
      | 159 => mov 0 (r 15+r 3)
      | _ => .rejected s

-- pcs lists the source PC of each actual transition, including the final RET.
inductive Path (e : RuntimeEnv) (i : Image) (start : State) : List Nat → State → Prop where
  | refl : Path e i start [] start
  | snoc {xs s t} : Path e i start xs s → step e i s = .more t → Path e i start (xs ++ [s.pc]) t
def Reaches (e : RuntimeEnv) (s t : State) : Prop := ∃ xs, Path e linked s xs t
def Ends (e : RuntimeEnv) (s : State) (xs : List Nat) (o : StepOutcome) : Prop :=
  ∃ ys t, Path e linked s ys t ∧ xs = ys ++ [t.pc] ∧ step e linked t = o
def Initial (d : World) (frame : Store) (n : Nat) (s : State) : Prop :=
  s.pc = 0 ∧ s.log = [] ∧ (s.r 4).toNat = d.sp ∧ MemoryInv d s.mem s.heap ∧
    Own frame s.heap (s.r 7) n
def AdequateAlloc (e : RuntimeEnv) (s : State) : Prop :=
  ∀ t, Reaches e s t → t.pc = 57 → ∃ u, e.invoke lean_nat_big_sub t = .ok u
def mix (a : W) (m : Nat) := a ^^^ ((a+w m) <<< 5)
def countdown : Nat → W → W
  | 0,a => a
  | m+1,a => countdown m (mix a m)

-- Closed trace, independent of execution. The invocation supplies the first
-- pointer and its observed count; every subsequently allocated cell is unique.
structure TraceEnv where
  rt : RuntimeEnv
  first : W
  count : Nat
def context (e : RuntimeEnv) (s : State) : TraceEnv := ⟨e,s.r 7,(header s.mem (s.r 7)).toNat⟩
def iteration (p q : W) (rc m : Nat) : List Event :=
  [.call lean_nat_big_eq [p,1] (some 0), .call lean_nat_big_sub [p,3] (some q),
    if rc = 1 then .call lean_dec_ref_cold [p] none else .store p (rc-1)] ++
  (if m < B then [] else [.call lean_uint64_of_big_nat [q] (some (w m))])
def T (n : Nat) (env : TraceEnv) : List Event :=
  (List.range (n+1-B)).flatMap fun j =>
    let m := n-j-1
    iteration (if j = 0 then env.first else env.rt.addr (m+1)) (predPtr env.rt m)
      (if j = 0 then env.count else 1) m
def Has (xs ys : List Nat) : Prop := ∃ a b, ys = a ++ xs ++ b
-- Independent source-PC schedule, including the last (untaken) JNE of each loop.
def remainderPCs : List Nat := [208,211,214,217,221,225,228,231]
def quadPCs : List Nat :=
  [288,292,295,299,302,306,309,313,316,320,323,327,330,334,337,341,344,348,351]
def bodyPCs (n : Nat) : List Nat :=
  [182,185,188,192] ++
  (if n % 4 = 0 then [] else [194] ++ (List.replicate (n % 4) remainderPCs).flatten) ++
  [233,237] ++ (if n < 4 then [] else
    [239,242,245,249,259,263,267,270,273,277,280] ++ (List.replicate (n / 4) quadPCs).flatten)
def taggedPCs (n : Nat) : List Nat := [121,124,127] ++ (if n = 0 then [129] else bodyPCs n)
def returnPCs : List Nat := [353,356,357,359,361]
def heapPCs (n rc : Nat) : List Nat :=
  (List.range (n+1-B)).flatMap fun j =>
    [32,37,40,45,47,49,54,57,62,65,68,71] ++
    (if j = 0 ∧ rc > 1 then [73,75] else [107,109,111,114,119]) ++ [78,82] ++
    (if j < n-B then [84,87,92,95,99,102,105] else [156,159,163,167,170,173,176])
def Routes (n rc : Nat) (xs : List Nat) : Prop :=
  xs = [0,2,4,5,8,11,15] ++
    (if n < B then taggedPCs n else [17] ++ heapPCs n rc ++ bodyPCs (B-1)) ++ returnPCs

-- Start immediately after the taken tag branch. Construct the entry instead
-- of assuming reachability, successful allocation, or a particular stack.
-- Path checks each decoded instruction up to the RET; the heap handoff uses
-- the same body at B-1 after the first scalar mix at 159..167.
def ScalarLaw : Prop :=
  ∀ (e : RuntimeEnv) (s : State) (n : Fin B),
    let start := {s with pc := 121, r := setReg s.r 14 (box n.val)}
    ∃ t ra, Ends e start (taggedPCs n.val ++ returnPCs) (.returned t ra) ∧
      t.r 0 = countdown n.val (s.r 3) ∧ t.heap = s.heap ∧ t.mem = s.mem ∧ t.log = s.log ∧
      t.r 4 = s.r 4 + 32 ∧ ra = w (read s.mem (s.r 4 + 24).toNat 8)
def SavedFrame (d : World) (s t : State) : Prop :=
  (t.r 4).toNat = d.sp-24 ∧ read t.mem (d.sp-24) 8 = (s.r 3).toNat ∧
  read t.mem (d.sp-16) 8 = (s.r 14).toNat ∧ read t.mem (d.sp-8) 8 = (s.r 15).toNat ∧
  read t.mem d.sp 8 = read s.mem d.sp 8
def Post (e : RuntimeEnv) (d : World) (frame : Store) (n : Nat) (s : State)
    (xs : List Nat) (t : State) (ra : W) : Prop :=
  t.pc = 361 ∧ t.r 0 = countdown n (s.r 6) ∧ (t.r 4).toNat = d.sp+8 ∧
  ra = w (read s.mem d.sp 8) ∧ (∀ j ∈ [3,5,12,13,14,15], t.r j = s.r j) ∧
  t.heap = frame ∧ MemoryInv d t.mem t.heap ∧ (∀ a, d.caller a → t.mem a = s.mem a) ∧
  (∀ p c, frame p = some c → ∀ a, extent p c a →
    ¬ (p = s.r 7 ∧ inside p.toNat 4 a) → t.mem a = s.mem a) ∧
  t.log = T n (context e s) ∧ Routes n (context e s).count xs
def Correct (e : RuntimeEnv) (d : World) (frame : Store) (n : Nat) (s : State) : Prop :=
  (∃ xs t ra, Ends e s xs (.returned t ra)) ∧
  (∀ xs t ra, Ends e s xs (.returned t ra) → Post e d frame n s xs t ra) ∧
  ∀ t, Reaches e s t → (∃ u, step e linked t = .more u) ∨ (∃ u ra, step e linked t = .returned u ra)
def ProgressProp : Prop :=
  ∀ e d frame n s, RuntimeLaws e d → Initial d frame n s → ∀ t, Reaches e s t →
    MemoryInv d t.mem t.heap ∧ dead t.pc = false ∧
    (t.pc = 109 → t.flag = false ∧ ∃ u, step e linked t = .more u ∧ u.pc = 111) ∧
    (t.pc = 47 → t.flag = true ∧ ∃ u, step e linked t = .more u ∧ u.pc = 49) ∧
    (∀ f, sites.lookup t.pc = some f → SavedFrame d s t ∧ ∃ c, Permitted d f t c ∧
      CallStepRel e t (step e linked t)) ∧
    ((∃ u, step e linked t = .more u) ∨ (∃ u ra, step e linked t = .returned u ra) ∨
     (∃ k u, step e linked t = .failed k u))
def UnsupportedProp : Prop := ∀ e i s, dead s.pc = true → step e i s = .unsupported s
def JoinedCountdownProp : Prop := ScalarLaw ∧
  ∀ (e : RuntimeEnv) (d : World) (frame : Store) (n : Nat) (s : State),
    RuntimeLaws e d → Initial d frame n s → AdequateAlloc e s → Correct e d frame n s

def PrivateReversible (initial failed : State) : Prop := failed.log = initial.log
def StockAllowed (s u : State) : Prop := PrivateReversible s u
def FailureProp : Prop :=
  ∀ e d frame n s, RuntimeLaws e d → Initial d frame n s →
    (¬ AdequateAlloc e s ↔ ∃ xs k u, Ends e s xs (.failed k u)) ∧
    ∀ xs t k u, Path e linked s xs t → step e linked t = .failed k u →
      t.pc = 57 ∧ e.invoke lean_nat_big_sub t = .error k ∧
      u = {t with log := t.log ++ [.failed lean_nat_big_sub [t.r 7,3] k]} ∧
      ¬ StockAllowed s u ∧ (StockAllowed s u → PrivateReversible s u)

def TaggedWitness (e : RuntimeEnv) (d : World) (n : Nat) : Prop :=
  ∃ frame s xs t ra, Initial d frame n s ∧ s.r 7 = box n ∧ AdequateAlloc e s ∧
    Ends e s xs (.returned t ra) ∧ Post e d frame n s xs t ra ∧ t.log = []
def HeapWitness (e : RuntimeEnv) (d : World) (n rc : Nat) : Prop :=
  ∃ frame s xs t ra u, Initial d frame n s ∧ (header s.mem (s.r 7)).toNat = rc ∧
    AdequateAlloc e s ∧ Ends e s xs (.returned t ra) ∧ Post e d frame n s xs t ra ∧
    Reaches e s u ∧ u.pc = 156 ∧ u.r 15 = w (limit-1) ∧ u.heap = frame ∧
    Has (if rc = 1 then [71,107,109,111,114,119,78] else [71,73,75,78]) xs ∧
    (n = B+1 → xs.count 32 = 2 ∧ Has [82,84,87,92,95,99,102,105,32] xs)
def Witnesses : Prop := ∃ e d, RuntimeLaws e d ∧
  TaggedWitness e d 0 ∧ TaggedWitness e d 1 ∧ TaggedWitness e d 3 ∧ TaggedWitness e d 4 ∧
  TaggedWitness e d 8 ∧ TaggedWitness e d (B-1) ∧
  HeapWitness e d B 1 ∧ HeapWitness e d B 2 ∧ HeapWitness e d (B+1) 1 ∧ HeapWitness e d (B+1) 2
def ExcludedProp : Prop := ∀ d frame n s, B ≤ n →
  ((header s.mem (s.r 7)).toInt = 0 ∨ (header s.mem (s.r 7)).toInt < 0) → ¬ Initial d frame n s
def LateFailureWitness : Prop := ∀ k : Failure, ∃ e d frame s t u xs,
  RuntimeLaws e d ∧ Initial d frame (B+1) s ∧ ¬ AdequateAlloc e s ∧
  Path e linked s xs t ∧ Has [84,87,92,95,99,102,105,32] xs ∧ t.pc = 57 ∧
  (header s.mem (s.r 7)).toNat = 1 ∧ t.heap (s.r 7) = none ∧ Own frame t.heap (e.addr B) B ∧
  t.log = iteration (s.r 7) (e.addr B) 1 B ++ [.call lean_nat_big_eq [e.addr B,1] (some 0)] ∧
  step e linked t = .failed k u ∧ u = {t with log := t.log ++ [.failed lean_nat_big_sub [e.addr B,3] k]} ∧
  ¬ StockAllowed s u

-- Mutants edit the actual symbol, relocation tuples or RIP-relative stub fields.
def edit (p v : Nat) : Image := {linked with text := code.set p v}
def first : Image := edit 41 0x13
def second : Image := {linked with text := (code.set 58 0xf2).set 59 1}
def swapped : Image := {second with text := second.text.set 41 0x13}
def inverted := edit 47 0x74
def relaSwap : Image := {linked with rela := linked.rela.map fun (g,f) =>
  (g, if g = 0x4b18 then lean_nat_big_sub else if g = 0x4b20 then lean_nat_big_eq else f)}
def stubSwap : Image := {linked with stubs := linked.stubs.map fun (p,b) =>
  (p, if p = 560 then b.set 2 0x9a else if p = 576 then b.set 2 0x82 else b)}
inductive Locus where
  | accept | bytes (index : Nat) | target (pc : Nat) | stub (plt : Nat) | relocation (slot : Nat)
  | domain (pc : Nat) (expected actual : Sym) | unresolved (pc : Nat)
  | branch (pc : Nat) | log (pc : Nat) | handoff (pc : Nat)
  deriving DecidableEq
def identityCheck (i : Image) : Locus :=
  match (List.range 376).find? (fun p => i.text[p]? != code[p]?) with
  | some p => .bytes p
  | none => if i.text.length = 376 then .accept else .bytes 376
def bindingCheck (i : Image) (p : Nat) : Locus :=
  let t := target code p
  if target i.text p ≠ t then .target p else
  if got i t ≠ got linked t then .stub t else
  if resolve i p ≠ resolve linked p then .relocation ((got linked t).getD 0) else .accept
-- With literal guards disabled, check the resolved signature at the call site
-- before consulting the external function. AL, pointer, UInt64 and void differ.
def domainCheck (i : Image) (p : Nat) : Locus :=
  match sites.lookup p, resolve i p with
  | some f, some g => if f = g then .accept else .domain p f g
  | _, _ => .unresolved p
def invokeChecked (e : RuntimeEnv) (i : Image) (guardTarget : Bool) (s : State) : Except Locus StepOutcome :=
  let b := bindingCheck i s.pc
  if guardTarget && b != .accept then .error b else
  match domainCheck i s.pc, resolve i s.pc with
  | .accept, some f => .ok (call e f s)
  | l, _ => .error l
def Plan (i : Image) (x y : Nat) : Prop :=
  decodeEdge i.text 40 = .call x 45 ∧ decodeEdge i.text 57 = .call y 62 ∧
  decodeEdge i.text 87 = .call 592 92 ∧ decodeEdge i.text 114 = .call 512 119 ∧
  decodeEdge i.text 369 = .call 512 374 ∧ decodeEdge i.text 47 = .fork 134 49
def BindingProp : Prop := Plan linked 560 576 ∧ identityCheck linked = .accept ∧
  (∀ p f, (p,f) ∈ sites → resolve linked p = some f ∧ bindingCheck linked p = .accept ∧
    domainCheck linked p = .accept) ∧
  (∀ e s f, sites.lookup s.pc = some f → invokeChecked e linked true s = .ok (call e f s))
def SwapProp : Prop :=
  (slice swapped.text 32 30 = (((slice code 32 30).set 9 0x13).set 26 0xf2).set 27 1) ∧
  swapped.text = ((code.set 41 0x13).set 58 0xf2).set 59 1 ∧
  Plan swapped 576 560 ∧ Plan first 576 576 ∧ Plan second 560 560 ∧
  identityCheck swapped = .bytes 41 ∧ identityCheck first = .bytes 41 ∧ identityCheck second = .bytes 58 ∧
  (∀ i ∈ [swapped,first], bindingCheck i 40 = .target 40 ∧
    domainCheck i 40 = .domain 40 lean_nat_big_eq lean_nat_big_sub) ∧
  (∀ i ∈ [swapped,second], bindingCheck i 57 = .target 57 ∧
    domainCheck i 57 = .domain 57 lean_nat_big_sub lean_nat_big_eq) ∧
  ∀ e d frame n s t, RuntimeLaws e d → Initial d frame n s → Reaches e s t → t.pc = 40 →
    invokeChecked e swapped true t = .error (.target 40) ∧
    invokeChecked e swapped false t = .error (.domain 40 lean_nat_big_eq lean_nat_big_sub) ∧
    ∃ a b, invokeChecked e second true t = .ok (.more a) ∧
      Path e second a [45,47,49,54] b ∧ b.pc = 57 ∧ b.r 6 = 3 ∧ b.r 7 = t.r 7 ∧
      invokeChecked e second true b = .error (.target 57) ∧
      invokeChecked e second false b = .error (.domain 57 lean_nat_big_sub lean_nat_big_eq)
def RelocationProp : Prop :=
  (∀ i ∈ [relaSwap,stubSwap], i.text = code ∧ Plan i 560 576 ∧ identityCheck i = .accept ∧
    resolve i 40 = some lean_nat_big_sub ∧ resolve i 57 = some lean_nat_big_eq ∧
    domainCheck i 40 = .domain 40 lean_nat_big_eq lean_nat_big_sub ∧
    domainCheck i 57 = .domain 57 lean_nat_big_sub lean_nat_big_eq) ∧
  relaSwap.stubs = linked.stubs ∧ got relaSwap 560 = some 0x4b18 ∧ got relaSwap 576 = some 0x4b20 ∧
  bindingCheck relaSwap 40 = .relocation 0x4b18 ∧ bindingCheck relaSwap 57 = .relocation 0x4b20 ∧
  stubSwap.rela = linked.rela ∧ got stubSwap 560 = some 0x4b20 ∧ got stubSwap 576 = some 0x4b18 ∧
  bindingCheck stubSwap 40 = .stub 560 ∧ bindingCheck stubSwap 57 = .stub 576
def ByteMutationProp : Prop :=
  (∀ p ∈ [40,57,87,114,369], ∀ j, j < 4 → ∀ v, v < 256 → code[p+1+j]? ≠ some v →
    let i := edit (p+1+j) v
    let delta := ((limit + v - code[p+1+j]?.getD 0) * 256^j) % 2^32
    let disp := (le (slice code (p+1) 4) + delta) % 2^32
    decodeEdge i.text p = .call (rel (p+5) 32 disp) (p+5) ∧ target i.text p ≠ target code p ∧
    identityCheck i = .bytes (p+1+j) ∧ (p ≠ 369 → bindingCheck i p = .target p)) ∧
  (∀ v, v < 256 → v ≠ 232 → slice (edit 369 v).text 369 5 = [v,138,0,0,0] ∧
    identityCheck (edit 369 v) = .bytes 369)
def BranchProp : Prop := Plan inverted 560 576 ∧ slice inverted.text 47 2 = [0x74,0x55] ∧
  identityCheck inverted = .bytes 47 ∧
  ∀ e d frame n s t xs, RuntimeLaws e d → Initial d frame n s → Path e linked s xs t →
    t.pc = 47 → 47 ∉ xs → Path e inverted s xs t ∧
    ∃ u, step e inverted t = .more u ∧ u.pc = 134 ∧ step e inverted u = .unsupported u
def logCheck (s t : State) : Locus :=
  if t.log.length = s.log.length+1 then .accept else .log s.pc
def handoffCheck (checkPC : Bool) (s : State) : Locus :=
  if checkPC && s.pc != 156 then .handoff s.pc else .accept
def CheckerKillProp : Prop :=
  ∃ e d frame s a b c, RuntimeLaws e d ∧ Initial d frame B s ∧ AdequateAlloc e s ∧
    Reaches e s a ∧ a.pc = 40 ∧ Plan swapped 576 560 ∧
    invokeChecked e swapped true a = .error (.target 40) ∧
    invokeChecked e swapped false a = .error (.domain 40 lean_nat_big_eq lean_nat_big_sub) ∧
    Reaches e s b ∧ b.pc = 75 ∧ (∃ good bad, step e linked b = .more good ∧
      saveCount b true = .more bad ∧ logCheck b good = .accept ∧ logCheck b bad = .log 75) ∧
    Reaches e s c ∧ c.pc = 156 ∧ handoffCheck true c = .accept ∧
    handoffCheck true {c with pc := 84} = .handoff 84 ∧ handoffCheck false {c with pc := 84} = .accept
def MutationProp : Prop := BindingProp ∧ SwapProp ∧ RelocationProp ∧ ByteMutationProp ∧
  BranchProp ∧ CheckerKillProp
def FreezeProp : Prop := TilingProp ∧ EdgeProp ∧ UnsupportedProp ∧ ProgressProp ∧
  JoinedCountdownProp ∧ FailureProp ∧ LateFailureWitness ∧ Witnesses ∧ ExcludedProp ∧ MutationProp
end Joined61
