import ParLLVMCheck
open ThreadRules LeanNative.IR.LNIR0
def main (a : List String) : IO UInt32 := do
  let m : Module := { moduleName := "sq", decls := [LeanNative.Replace.lower "sq" (seqK sqE)] }
  for (w, mn) in [(1, 0), (2, 0), (3, 0), (4, 0), (8, 0), (16, 0), (4, 65536)] do
    let some m' := installPar m "sq" sqE w mn | throw (.userError "install refused")
    let some ll := lowerPar m' "sq" sqE w mn | throw (.userError "lowering refused")
    unless threadsOk m' ll "sq" sqE w mn do throw (.userError "check refused")
    IO.FS.writeFile s!"{a[0]!}/sq_w{w}_{mn}.ll" (LeanNative.Backend.LLVMAst.PP.ppModule ll)
  return 0
