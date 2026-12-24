/-
Copyright (c) 2026 LFG Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Util.Path

/-!
# Which modules belong to the toolchain

Decided by where the `.olean` lies, never by the module's name: a user may call a module `Std.Mine`.
-/

namespace LeanNative.IR

initialize toolchainLibCache : IO.Ref (Option System.FilePath) ← IO.mkRef none

/-- Whether the `.olean` that `modName` resolves to lies in the toolchain's library directory, both
    paths resolved. `false` when that cannot be determined. -/
def isToolchainModule (modName : Lean.Name) : IO Bool := do
  try
    let lib ← match ← toolchainLibCache.get with
      | some lib => pure lib
      | none => IO.FS.realPath ((← Lean.findSysroot) / "lib" / "lean")
    toolchainLibCache.set (some lib)
    let olean ← IO.FS.realPath (← Lean.findOLean modName)
    return olean.toString.startsWith (lib.toString.push System.FilePath.pathSeparator)
  catch _ => return false

end LeanNative.IR
