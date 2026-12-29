/-
Reads what `Proofs.lean` compiled to and says which claims it proves. Nothing
in the proofs runs here, so nothing they define can change what is reported.

    lean --run Checker.lean module.name...
-/
import Lean
open Lean

/-- The axioms that Lean's own library rests on. A proof may use no others. -/
def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Every axiom that `name` rests on. -/
partial def axiomsOf (env : Environment) (name : Name) (state : NameSet × List Name) : NameSet × List Name :=
  if state.1.contains name then state else
  let state := (state.1.insert name, state.2)
  match env.find? name with
  | none => state
  | some info =>
    let state := match info with
      | .axiomInfo _ => (state.1, name :: state.2)
      | _ => state
    let used := info.type.getUsedConstants ++
      ((info.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    let used := match info with
      | .inductInfo of => used ++ of.ctors.toArray
      | _ => used
    used.foldl (fun state next => axiomsOf env next state) state

def dotted (parts : List String) : Name := parts.foldl Name.str .anonymous

/-- Is there a theorem of this claim, as `Model` states it? -/
def proves (env : Environment) (claim : List String) (strength : String) : Option (List Name) := do
  let stated := dotted (["Claim"] ++ claim ++ [strength])
  let proof := dotted (["Proof"] ++ claim ++ [strength])
  let from_ ← env.getModuleIdxFor? stated
  guard (env.header.moduleNames[from_.toNat]! == `Model)
  let .thmInfo theorem_ ← env.find? proof | none
  guard (theorem_.type == mkConst stated)
  pure ((axiomsOf env proof ({}, [])).2.filter (!allowed.contains ·))

def main (claims : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Proofs }] {} (loadExts := false)
  for claim in claims do
    let parts := claim.splitOn "."
    let found := ["always", "holds"].filterMap (fun strength => (proves env parts strength).map (strength, ·))
    match found.find? (·.2.isEmpty), found.head? with
    | some (strength, _), _ => IO.println s!"{claim} {strength}"
    | none, some (_, extra) => IO.println s!"{claim} rests {", ".intercalate (extra.map toString)}"
    | none, none => IO.println s!"{claim} none"
