import Lean
open Lean
def md (e : Expr) : Expr := .mdata (KVMap.empty.insert `note (.ofNat 7)) e
def nat := mkConst ``Nat
def T := mkConst `T
def pi (n : Name) (d b : Expr) := Expr.forallE n d b .default
def ty := mkSort 1
def decls : List (String × Declaration) := [
 ("plain", .inductDecl [] 0 [{ name := `T, type := ty, ctors := [⟨`T.a, pi `x (md nat) T⟩, ⟨`T.b, pi `y (md (pi `z (md nat) (mkConst ``Bool))) T⟩] }] false),
 ("recarg", .inductDecl [] 0 [{ name := `T, type := ty, ctors := [⟨`T.a, T⟩, ⟨`T.b, pi `y T (pi `z (pi `w (md nat) T) T)⟩] }] false),
 ("param", .inductDecl [] 1 [{ name := `T, type := pi `α (md ty) (pi `n (md nat) ty), ctors := [⟨`T.a, pi `α (md ty) (pi `n (md nat) (pi `x (md (.bvar 1)) (mkApp2 T (.bvar 2) (md (.bvar 1)))))⟩] }] false),
 ("nested", .inductDecl [] 0 [{ name := `T, type := ty, ctors := [⟨`T.a, pi `xs (mkApp (mkConst ``List [0]) T) (pi `m (md nat) T)⟩] }] false),
 ("prop", .inductDecl [] 0 [{ name := `T, type := pi `n (md nat) (mkSort 0), ctors := [⟨`T.a, pi `n (md nat) (mkApp T (md (.bvar 0)))⟩] }] false)]
def main (a : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for (k, d) in decls do
    let env ← importModules #[{ module := `Init }] {} 0
    match env.addDeclCore 0 1000 d none with
    | .error e => IO.println s!"{k}: kernel refuses: {← (e.toMessageData {}).toString}"
    | .ok env =>
      let ns := env.constants.map₂.toList.filter fun (_, c) => (c.type.find? (·.isMData)).isSome
      IO.println s!"{k}: metadata in {ns.map (·.1)}"
      let env := env.setMainModule `Tree
      writeModule env (System.FilePath.mk a.head! / s!"{k}.olean")
