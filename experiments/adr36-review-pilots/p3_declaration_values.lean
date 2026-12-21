import Lean

/-!
# Pilot P3: a fingerprint of each declaration, with its value

ADR 0036 checks that a restructure keeps the public API with a snapshot of signatures. This
script tests a stronger and smaller check: one line for each authored declaration of the selected
modules with a hash of its type and a hash of its value. A theorem has no value hash: its proof
can change freely.

Two kinds of names change when declarations move between files although the source text is the
same, so the script removes them before it hashes:

- A private name contains the name of its module. The script uses the user name.
- Lean numbers the helper declarations that it generates (`match_1`, `_proof_2`) by file. The
  script replaces each reference to a helper with the fingerprint of the helper.

    LEAN_PATH=LIB lean --run p3_declaration_values.lean MODULE_PREFIX ROOT_MODULE... > OUT
-/

open Lean

/-- The name without the module part of a private name. -/
def stableName (name : Name) : Name := privateToUserName name

/-- Whether Lean generated the declaration as a helper of an authored declaration. -/
def isHelper (name : Name) : Bool :=
  let name := stableName name
  name.isInternalDetail || match name with
    | .str _ last => last.startsWith "eq_" || last == "splitter" || last.startsWith "match_"
    | _ => false

/-- The fingerprints of helper declarations, and the helpers whose fingerprint is in work. -/
structure Fingerprints where
  /-- The fingerprint of each helper that is done. -/
  done : NameMap UInt64 := {}
  /-- The helpers on the current path, to stop at a helper that refers to itself. -/
  open_ : NameSet := {}

mutual

/-- The hash of an expression with stable names for private constants and fingerprints for
helpers. -/
partial def exprHash (env : Environment) (e : Expr) : StateM Fingerprints UInt64 := do
  let mut names : NameMap Name := {}
  for name in e.getUsedConstants do
    if isHelper name then
      names := names.insert name (.num `helper (← helperHash env name).toNat)
    else
      names := names.insert name (stableName name)
  let renamed := e.replace fun
    | .const name levels => some (.const (names.getD name name) levels)
    | _ => none
  return renamed.hash

/-- The fingerprint of a helper: its type, and its value unless it is a theorem. A helper that
refers to itself gets the shared recursion marker hash (`` `self ``) at the inner reference. -/
partial def helperHash (env : Environment) (name : Name) : StateM Fingerprints UInt64 := do
  if let some found := (← get).done.find? name then return found
  if (← get).open_.contains name then return hash `self
  let some info := env.find? name | return hash (stableName name)
  modify fun s => { s with open_ := s.open_.insert name }
  let typeHash ← exprHash env info.type
  let valueHash ← match info with
    | .thmInfo _ | .axiomInfo _ | .quotInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure 0
    | .defnInfo _ | .opaqueInfo _ => match info.value? (allowOpaque := true) with
      | some value => exprHash env value
      | none => pure 0
  let result := mixHash typeHash valueHash
  modify fun s => { done := s.done.insert name result, open_ := s.open_.erase name }
  return result

end

/-- The kind of a constant, as one word. -/
def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"
  | .axiomInfo _ => "axiom" | .quotInfo _ => "quot"

/-- Print one line for each authored declaration that a module with the given prefix owns. -/
def main (arguments : List String) : IO UInt32 := do
  let modulePrefix :: roots := arguments | throw <| IO.userError "usage: MODULE_PREFIX ROOT_MODULE..."
  initSearchPath (← findSysroot)
  let imports := roots.toArray.map fun root => ({ module := root.toName } : Import)
  let env ← importModules imports {} (level := .private)
  let mut lines : Array String := #[]
  let mut state : Fingerprints := {}
  for (name, info) in env.constants.toList do
    if isHelper name then continue
    let some index := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[index.toNat]!
    unless modulePrefix.toName.isPrefixOf owner do continue
    let (typeHash, afterType) := (exprHash env info.type).run state
    state := afterType
    let mut value := "-"
    unless info matches .thmInfo _ do
      if let some body := info.value? (allowOpaque := true) then
        let (bodyHash, afterBody) := (exprHash env body).run state
        state := afterBody
        value := toString bodyHash
    lines := lines.push s!"{stableName name}\t{kindOf info}\t{typeHash}\t{value}"
  for line in lines.qsort (· < ·) do IO.println line
  return 0
