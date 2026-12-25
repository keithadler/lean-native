import Lean
/-! `Index.lean SRC DST MODE MODULE`: rewrites the name index of a module file, which `import` reads since Lean 4.37, and leaves
the arrays `constNames` and `constants` as they are. -/
open Lean
def map (g : Name → ConstantInfo → Option (Name × ConstantInfo)) (d : ModuleData) : ConstTrie ConstantInfo :=
  let ps := (d.constNames.zip d.constants).filterMap fun (n, c) => g n c
  .ofArrays (ps.map (·.1)) (ps.map (·.2))
def value (v : Expr) : ConstantInfo → ConstantInfo
  | .defnInfo x => .defnInfo { x with value := v }
  | c => c
def find (d : ModuleData) (n : Name) : ConstantInfo := (d.constants.find? (·.name == n)).get!
partial def root (f : Array (ConstTrie ConstantInfo) → Array (ConstTrie ConstantInfo)) : ConstTrie ConstantInfo → ConstTrie ConstantInfo
  | .inner k cs => .inner k (f cs)
  | .node k v cs => .node k v (f cs)
  | t => t
def main (a : List String) : IO UInt32 := do
  let [src, dst, mode, mod] := a | return 2
  let (d, _) ← readModuleData src
  let t := d.constTrie?.get!
  let other := (find d `other).value!
  let d' ← match mode with
    | "keep" => pure { d with constTrie? := some (map (fun n c => some (n, c)) d) }
    | "none" => pure { d with constTrie? := none }
    | "value" => pure { d with constTrie? := some (map (fun n c => some (n, if n == `f then value other c else c)) d) }
    | "missing" => pure { d with constTrie? := some (map (fun n c => if n == `other then none else some (n, c)) d) }
    | "extra" => pure { d with constTrie? := some (.ofArrays (d.constNames.push `more) (d.constants.push (find d `other))) }
    | "swapped" => pure { d with constTrie? := some (map (fun n c => some (n, if n == `f then find d `other else c)) d) }
    | "order" => pure { d with constTrie? := some (root Array.reverse t) }
    | "twice" => pure { d with constTrie? := some (root (fun cs => cs ++ cs) t) }
    | "leafkey" => pure { d with constTrie? := some (root (·.map fun | .leaf k v => if k == `other then .leaf `renamed v else .leaf k v | c => c) t) }
    | "aux" => pure { d with extraConstTrie? := some (.ofNames (d.extraConstNames.push `ghost)) }
    | "hash" => pure d
    | "auxnone" => pure { d with extraConstTrie? := none }
    | _ => return 2
  saveModuleData dst mod.toName d'
  if mode == "hash" then
    -- The stored hash of the name `other`, wherever the file has it.
    let h := (`other : Name).hash
    let mut b ← IO.FS.readBinFile dst
    let mut n := 0
    for i in [0 : b.size / 8] do
      if (List.range 8).all fun j => b[8 * i + j]! == (h >>> (8 * j).toUInt64).toUInt8 then
        b := b.set! (8 * i) (b[8 * i]! ^^^ 1); n := n + 1
    if n == 0 then return 3
    IO.FS.writeBinFile dst b
  return 0
