import Lean

/-! Export declaration fingerprints from compiled package modules. -/

open Lean

/-- The name without the module part of a private name. -/
def stableName (name : Name) : Name := privateToUserName name

/-- Whether Lean recorded a source range for this declaration. -/
def authored (env : Environment) (name : Name) : Bool :=
  (declRangeExt.find? (level := .server) env name).isSome

/-- Whether Lean generated the declaration as a helper of an authored declaration. -/
def isHelper (env : Environment) (name : Name) : Bool := Id.run do
  if authored env name then return false
  let name := stableName name
  return name.isInternalDetail || match name with
    | .str _ last => last.startsWith "eq_" || last.startsWith "_proof_" || last == "splitter" || last.startsWith "match_"
    | _ => false

/-- Erase proofs before descending into them. Infer types in the original binder context. -/
partial def eraseProofs (e : Expr) : MetaM Expr := do
  if ← Meta.isProof e then return mkConst `proof
  match e with
  | .app .. => e.withApp fun f args => do return mkAppN (← eraseProofs f) (← args.mapM eraseProofs)
  | .lam n d b bi | .forallE n d b bi =>
    let body ← Meta.withLocalDecl n bi d fun x => do
      return (← eraseProofs (b.instantiate1 x)).abstract #[x]
    let domain ← eraseProofs d
    return if e.isLambda then e.updateLambdaE! domain body else e.updateForallE! domain body
  | .letE n t v b nd =>
    let body ← Meta.withLetDecl n t v (nondep := nd) fun x => do
      return (← eraseProofs (b.instantiate1 x)).abstract #[x]
    return e.updateLetE! (← eraseProofs t) (← eraseProofs v) body
  | .proj n i b => return .proj n i (← eraseProofs b)
  | .mdata _ b => eraseProofs b
  | _ => return e

/-- Cache the hashes of shared compiler helpers across declarations. -/
abbrev FingerprintM := StateRefT (NameMap UInt64) MetaM

/-- Return the body whose computation the preservation gate checks. -/
def computation : ConstantInfo → Option Expr
  | .defnInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

/-- Rename constant and projection references, including nested structure projections. -/
partial def normalizeNames (names : NameMap Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n ls => (names.find? n).map fun stable => .const stable ls
    | .proj n i b => (names.find? n).map fun stable => .proj stable i (normalizeNames names b)
    | _ => none

mutual

/-- Replace module-local names and helper references before hashing. -/
partial def exprHash (e : Expr) : FingerprintM UInt64 := do
  let mut names : NameMap Name := {}
  for n in e.getUsedConstants do
    if isHelper (← getEnv) n then names := names.insert n (.num `helper (← helperHash n).toNat)
    else if isPrivateName n then names := names.insert n (stableName n)
  return if names.isEmpty then e.hash else (normalizeNames names e).hash

/-- Fold the type and proof-erased value of each referenced helper into its caller. -/
partial def helperHash (name : Name) : FingerprintM UInt64 := do
  if let some h := (← get).find? name then return h
  modify (·.insert name (hash `self))
  let info ← getConstInfo name
  let t ← exprHash info.type
  let v ← match computation info with
    | some body => do exprHash (← eraseProofs body)
    | none => pure 0
  let h := mixHash t v
  modify (·.insert name h)
  return h

end

/-- The kind of a constant, as one word. -/
def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"
  | .axiomInfo _ => "axiom" | .quotInfo _ => "quot"

/-- Follow exported imports in reverse topological order from each entry module. -/
def exportedModules (env : Environment) (entries : Array Name) : NameSet := Id.run do
  let mut exported := entries.foldl (·.insert ·) ({} : NameSet)
  for i in (List.range env.header.modules.size).reverse do
    if exported.contains env.header.modules[i]!.module then
      for dep in env.header.moduleData[i]!.imports do
        if dep.isExported then exported := exported.insert dep.module
  return exported

/-- Use each independent import root when the input lists all files of a package.
Importing every file gives access to its data. It does not make a private import public. -/
def packageRoots (env : Environment) (modules : Array Name) : Array Name := Id.run do
  let mut dependencies : NameSet := {}
  for name in modules do
    if let some idx := env.getModuleIdx? name then
      for dep in env.header.moduleData[idx.toNat]!.imports do
        dependencies := dependencies.insert dep.module
  return modules.filter (!dependencies.contains ·)

/-- Find the inductive declaration that owns a generated member. -/
def parentInductive? (env : Environment) : ConstantInfo → Option Name
  | .ctorInfo c => some c.induct
  | .recInfo r => some r.getMajorInduct
  | i => env.getProjectionStructureName? i.name

/-- Check each enclosing namespace for an owning inductive. -/
def hasOwnerPrefix (owns : Name → Bool) : Name → Bool
  | .str p _ | .num p _ => owns p || hasOwnerPrefix owns p
  | .anonymous => false

/-- Serialize the kernel type, computation, constructor signatures and axiom dependencies. -/
def fingerprint (info : ConstantInfo) (package visibility origin : String) : FingerprintM Json := do
  let mut ctors : Array (String × String) := #[]
  if let .inductInfo iv := info then
    for ctor in iv.ctors do
      ctors := ctors.push ((stableName ctor).toString, toString (← exprHash (← getConstInfo ctor).type))
  let body ← (computation info).mapM fun v => do return toString (← exprHash (← eraseProofs v))
  let axioms := (← collectAxioms info.name).map ((·.toString) ∘ stableName)
  return Json.mkObj [
    ("userName", toJson (stableName info.name).toString), ("package", toJson package),
    ("visibility", toJson visibility), ("origin", toJson origin), ("kind", toJson (kindOf info)),
    ("normalizedTypeHash", toJson (toString (← exprHash info.type))), ("proofErasedValueHash", toJson body),
    ("constructorSignatures", toJson (ctors.qsort (·.1 < ·.1))), ("axioms", toJson (axioms.qsort (· < ·)))]

/-- Collect selected declarations and reject ambiguous private user names before writing output. -/
def rows (package : String) (modulePrefix : Name) (entries : Array Name)
    (owned : Option NameSet) : FingerprintM (Array String) := do
  let env ← getEnv
  let exported := exportedModules env entries
  let isPublic := fun n owner => !isPrivateName n && exported.contains owner
  let hiddenInductive := fun idx n => env.getModuleIdxFor? n == some idx &&
    (env.find? n).any (·.isInductive) && authored env n &&
    !isPublic n env.header.modules[idx.toNat]!.module
  let mut privateNames : Std.HashMap String (Name × Name) := {}
  let mut result := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.modules[idx.toNat]!.module
    unless modulePrefix.isPrefixOf owner && (owned.all (·.contains owner)) && !isHelper env name do continue
    let publicDecl := isPublic name owner
    let source := authored env name
    unless publicDecl || source || (parentInductive? env info).any (hiddenInductive idx) ||
      hasOwnerPrefix (hiddenInductive idx) name do continue
    let user := (stableName name).toString
    unless publicDecl do
      if let some (other, mod) := privateNames[user]? then
        throwError "Private name {user} is ambiguous: {other.toString} in {mod} and {name.toString} in {owner}. Rename one declaration."
      privateNames := privateNames.insert user (name, owner)
    let vis := if publicDecl then "exported" else "private"
    let origin := if source then "authored" else "generated"
    let row ← fingerprint info package vis origin
    result := result.push ([user, package, vis, origin, kindOf info], row.compress)
  return (result.qsort (·.1 < ·.1)).map (·.2)

/-- Load all compiled parts and fingerprint declarations visible from the selected roots. -/
unsafe def exportRows (package modPrefix output : String) (roots : List String)
    (limitOwnership : Bool) : IO Unit := do
  let entries := roots.toArray.map String.toName
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (entries.map fun n => { module := n }) {} (level := .private) (loadExts := true)
  let owned := if limitOwnership then some (entries.foldl (·.insert ·) ({} : NameSet)) else none
  let roots := if limitOwnership then packageRoots env entries else entries
  let opts := maxHeartbeats.set {} 0
  let lines ← ((rows package modPrefix.toName roots owned).run' {}).run'.toIO'
    { fileName := output, fileMap := default, options := opts } { env }
  IO.FS.withFile output .write fun handle => lines.forM handle.putStrLn

/-- Accept a package label, module prefix, destination and either roots or a module list. -/
unsafe def main (args : List String) : IO UInt32 := do
  if let "--package" :: pkg :: "--prefix" :: pref :: "--output" :: out :: rest := args then
    let roots ← match rest with
      | ["--package-modules", path] =>
        if !path.isEmpty && !path.startsWith "-" then
          let content ← IO.FS.readFile path
          pure ((content.splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty))
        else pure rest
      | _ => pure rest
    if !roots.isEmpty && (pkg :: pref :: out :: roots).all (fun s => !s.isEmpty && !s.startsWith "-") then
      exportRows pkg pref out roots (rest.head? == some "--package-modules")
      return 0
  IO.eprintln "Usage: --package LABEL --prefix MODULE_PREFIX --output PATH (ROOT_MODULE... | --package-modules PATH)"
  return 2
