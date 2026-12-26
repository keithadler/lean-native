import ArmLower.Compress
import LeanNative.Backend.LLVMAst.PP

/-! The LLVM route of `compress`: the modules of `lowerModule` as text and a C program that compares them with
`K.denote`. Needs LLVM 19 or later for `llvm.experimental.vector.compress`.
`lake env lean --run test/Llvm.lean DIR`, then `clang -O2 DIR/*.ll DIR/main.c` and run it. -/

open LeanNative.Loop ArmLower Programs LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst.PP

def commas (l : List Nat) : String := ",".intercalate (l.map toString)

def rand (seed n : Nat) : ByteArray := Id.run do
  let mut g := mkStdGen seed
  let mut b := ByteArray.empty
  for _ in [0:n] do
    let (x, h) := randNat g 0 255
    g := h; b := b.push x.toUInt8
  return b

def main (args : List String) : IO Unit := do
  let dir := args.headD "."
  let mut decls := "#include <stdio.h>\n#include <string.h>\n#include <stdint.h>\n"
  let mut calls := ""
  let mut i := 0
  for (k, w) in [(compress32K, IntWidth.i32), (compress64K, .i64), (compress32x16K, .i32)] do
    IO.FS.writeFile s!"{dir}/{k.name}.ll" (ppModule (lowerModule k))
    decls := decls ++ s!"void *{k.name}(const void *, uint64_t, uint{w.bits}_t, void *, uint64_t);\n"
    for n in [0, 4, 8, 60, 64, 68, 200, 4012] do
      for limit in [0, 2 ^ (w.bits - 1), 2 ^ w.bits - 1] do
        let data := rand i n
        let xs := [Arg.bytes data, .word w (BitVec.ofNat _ limit)]
        let .buf out := k.denote xs | throw (IO.userError "no buffer")
        unless k.inBounds xs do throw (IO.userError "out of contract")
        decls := decls ++ s!"static const unsigned char in{i}[] = \{{commas (data.toList.map (·.toNat) ++ [0])}}, " ++
          s!"out{i}[] = \{{commas (out.toList.map (·.toNat))}};\n"
        calls := calls ++ s!"  memset(b, 0xcc, sizeof b); {k.name}(in{i}, {n}, {limit}ull, b, sizeof out{i});\n" ++
          s!"  if (memcmp(b, out{i}, sizeof out{i})) bad++, printf(\"case {i}: {k.name}, {n} bytes\\n\");\n"
        i := i + 1
  IO.FS.writeFile s!"{dir}/main.c" (decls ++ "static unsigned char b[8192];\nint main(void) {\n  int bad = 0;\n" ++ calls ++
    s!"  printf(\"{i} cases, %d failures\\n\", bad);\n  return bad != 0;\n}\n")
