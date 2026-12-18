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

/-- Recognize Lean's aux_def spelling only for registered handlers. Keep the
namespace, exact parser key and ordinal. Reject identities shared by two modules. -/
private def handlerNames (env : Environment) (owns : Name → Bool) (attr : KeyedDeclsAttribute α)
    (rule tag : Name) (kind : String) (initial : NameMap Name := {}) : MetaM (NameMap Name) := do
  let table := (attr.ext.getState env).table
  let mut names := initial
  let mut seen : NameMap Name := {}
  for (key, entries) in table.fold (fun acc k es => (k, es) :: acc) [] do
    for entry in entries do
      let n := entry.declName
      let some idx := env.getModuleIdxFor? n | continue
      let owner := env.header.modules[idx.toNat]!.module
      unless owns owner do continue
      let .str ns last := stableName n | continue
      let base := `_aux ++ owner ++ `_ ++ rule ++ key
      let stem := String.intercalate "_" (base.components.map (·.toString (escape := false))) ++ "_"
      unless last.startsWith stem do continue
      let some ordinal := (last.drop stem.length).toString.toNat? | continue
      let id := Name.num (ns ++ tag ++ key) ordinal
      if let some previous := seen.find? id then
        throwError "Ambiguous {kind} handler {id} in {previous} and {owner}. Put the {kind} rules for {key} in one module."
      if env.contains id then
        throwError "Registered {kind} handler {n} in {owner} conflicts with {id}. Move the {kind} rules to a different namespace."
      seen := seen.insert id owner
      names := names.insert n id
  return names

/-- Match the literal that Lean puts in the last argument of a registration call. -/
private def registrationLiteral : Name → Expr
  | .anonymous => mkConst ``Name.anonymous
  | .str p s => mkApp2 (mkConst ``Name.mkStr) (registrationLiteral p) (mkStrLit s)
  | .num p i => mkApp2 (mkConst ``Name.mkNum) (registrationLiteral p) (mkNatLit i)

/-- Keep the scope number and local ordinal of a compiler-generated registration name. -/
private def registrationId? (owner n : Name) (stem : String) : Option Name := do
  let .str ns last := n.eraseMacroScopes | none
  guard (last == stem)
  let .num (.str (.str (.num p scope) "_hygCtx") "_hyg") index := n | none
  let base := Name.str (.str ns stem) "_@"
  guard (p == base ++ owner)
  return .num (.str (.str (.num base scope) "_hygCtx") "_hyg") index

/-- The generated identities, registration bodies and private targets of syntax quotations. -/
structure FingerprintNames where
  ids : NameMap Name
  initializers : NameMap Expr := {}
  privateRefs : ExprStructMap Expr := {}

/-- Normalize the compiler-supplied self reference only in the registration's reference slot. -/
private def registrationBody (name id : Name) (body : Expr) : Expr := Id.run do
  let original := registrationLiteral name
  let stable := registrationLiteral (mkPrivateNameCore .anonymous id)
  if body.isAppOfArity ``registerTraceClass 3 && body.appArg! == original then
    return mkApp body.appFn! stable
  if body.isAppOfArity ``registerBuiltinAttribute 1 then
    let attr := body.appArg!
    if attr.isAppOf ``AttributeImpl.mk then
      let core := attr.getAppArgs[0]!
      if core.isAppOf ``AttributeImplCore.mk && core.getAppArgs[0]! == original then
        let core' := mkAppN core.getAppFn (core.getAppArgs.set! 0 stable)
        return mkApp body.appFn! (mkAppN attr.getAppFn (attr.getAppArgs.set! 0 core'))
  return body

/-- Derive the initializer from Lean's table, including standalone IO Unit commands. -/
private def initializer? (env : Environment) (n : Name) : Option Name :=
  if isIOUnitInitFn env n then some n else getInitFnNameFor? env n

/-- Identify only package-owned registrations and authored private quotation targets.
Reject ambiguous generated identities before comparing the two inventories. -/
private unsafe def fingerprintNames (env : Environment) (owns : Name → Bool) : MetaM FingerprintNames := do
  let macros ← handlerNames env owns Elab.macroAttribute `macroRules `_macroRules "macro"
  let ids ← handlerNames env owns Elab.Tactic.tacticElabAttribute `elabRules `_elabRules "tactic" macros
  let mut result : FingerprintNames := { ids }
  let mut seen : NameMap Name := {}
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.modules[idx.toNat]!.module
    unless owns owner do continue
    if isPrivateName n && authored env n && !isHelper env n then
      let target := registrationLiteral (mkPrivateNameCore .anonymous (stableName n))
      result := { result with privateRefs := result.privateRefs.insert (registrationLiteral n) target }
    let some init := initializer? env n | continue
    unless env.getModuleIdxFor? init == some idx && isPrivateName init do continue
    let some initId := registrationId? owner (stableName init) "initFn" | continue
    let some body := (env.find? init).bind (·.value?) | continue
    let mut pairs := [(init, initId)]
    let mut normalized := registrationBody init initId body
    let proc := body.isAppOfArity ``Meta.Simp.registerSimprocAttr 4
    if proc || body.isAppOfArity ``Meta.registerSimpAttr 3 || body.isAppOfArity ``registerLabelAttr 3 then
      if let some extId := registrationId? owner n (if proc then "extProc" else "ext") then
        pairs := (n, extId) :: pairs
        if !body.isAppOf ``registerLabelAttr && body.appArg! == registrationLiteral n then
          normalized := mkApp body.appFn! (registrationLiteral extId)
    for (original, id) in pairs do
      if let some previous := seen.find? id then
        throwError "Ambiguous registration {id} in {previous} and {owner}. Declare the extensions in different namespaces."
      if env.contains id then
        throwError "Registration {original} in {owner} conflicts with {id}. Rename {id} or move the attribute to another namespace."
      seen := seen.insert id owner
      result := { result with ids := result.ids.insert original id }
    result := { result with initializers := result.initializers.insert init normalized }
  return result

/-- Only the resolved declaration slot of a quotation may refer to a relocated private name.
Keep any projection suffix, other candidates and arbitrary name literals unchanged. -/
private def normalizeQuotedRefs (refs : ExprStructMap Expr) (e : Expr) : Expr :=
  e.replace fun sub => do
    guard (sub.isAppOfArity ``Syntax.Preresolved.decl 2)
    let target ← refs[(sub.appFn!.appArg! : ExprStructEq)]?
    return mkApp2 sub.getAppFn target sub.appArg!

/-- Module moves change the scopes in hygienic universe names. Replace each such
name with its binding position, counting ordinary parameters too. -/
def normalizeLevels (info : ConstantInfo) (e : Expr) : Expr :=
  if info.levelParams.any (·.hasMacroScopes) then
    e.instantiateLevelParams info.levelParams (info.levelParams.zipIdx.map fun (n, i) =>
      .param (if n.hasMacroScopes then .num .anonymous i else n))
  else e

/-- Cache the hashes of shared compiler helpers across declarations. -/
abbrev FingerprintM := ReaderT FingerprintNames (StateRefT (NameMap UInt64) MetaM)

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

/-- Hash each name component with its constructor tag, including numeric helper hashes. -/
private def nameHash64 : Name → UInt64
  | .anonymous => 0
  | .str p s => mixHash (mixHash 1 (nameHash64 p)) (hash s)
  | .num p n => mixHash (mixHash 2 (nameHash64 p)) (hash (toString n))

/-- Hash universe structure without using the truncated cached level hash. -/
private def levelHash64 : Level → UInt64
  | .zero => 0
  | .succ u => mixHash 1 (levelHash64 u)
  | .max u v => mixHash 2 (mixHash (levelHash64 u) (levelHash64 v))
  | .imax u v => mixHash 3 (mixHash (levelHash64 u) (levelHash64 v))
  | .param n => mixHash 4 (nameHash64 n)
  | .mvar id => mixHash 5 (nameHash64 id.name)

/-- Tag binder explicitness so explicit/implicit signature changes alter the hash. -/
private def binderInfoTag : BinderInfo → UInt64
  | .default => 0
  | .implicit => 1
  | .strictImplicit => 2
  | .instImplicit => 3

/-- Hash the expression tree once per shared subterm with full-width intermediate hashes. -/
private partial def hashExpr64 (e : Expr) : StateM (ExprStructMap UInt64) UInt64 := do
  if let some h := (← get)[(e : ExprStructEq)]? then return h
  let h ← match e with
    | .bvar i => pure (mixHash 0 (hash i))
    | .fvar id => pure (mixHash 1 (nameHash64 id.name))
    | .mvar id => pure (mixHash 2 (nameHash64 id.name))
    | .sort u => pure (mixHash 3 (levelHash64 u))
    | .const n us => pure (us.foldl (fun h u => mixHash h (levelHash64 u)) (mixHash 4 (nameHash64 n)))
    | .app f a => pure (mixHash 5 (mixHash (← hashExpr64 f) (← hashExpr64 a)))
    | .lam _ t b bi | .forallE _ t b bi =>
      pure (mixHash (if e.isLambda then 6 else 7)
        (mixHash (binderInfoTag bi) (mixHash (← hashExpr64 t) (← hashExpr64 b))))
    | .letE _ t v b _ =>
      pure (mixHash 8 (mixHash (← hashExpr64 t) (mixHash (← hashExpr64 v) (← hashExpr64 b))))
    | .lit (.natVal n) => pure (mixHash 9 (hash (toString n)))
    | .lit (.strVal s) => pure (mixHash 10 (hash s))
    | .mdata _ b => hashExpr64 b
    | .proj n i b => pure (mixHash 12 (mixHash (nameHash64 n) (mixHash (hash i) (← hashExpr64 b))))
  modify (·.insert e h)
  return h

/-- Format all 64 bits as sixteen lowercase hexadecimal digits. -/
private def hexHash (h : UInt64) : String := h.toBitVec.toHex

mutual

/-- Replace module-local names and helper references before hashing. -/
partial def exprHash (info : ConstantInfo) (e : Expr) : FingerprintM UInt64 := do
  let mut names : NameMap Name := {}
  for n in e.getUsedConstants do
    if let some id := (← read).ids.find? n then names := names.insert n id
    else if isHelper (← getEnv) n then names := names.insert n (.num `helper (← helperHash n).toNat)
    else if isPrivateName n then names := names.insert n (stableName n)
  let e := normalizeLevels info e
  let e := normalizeQuotedRefs (← read).privateRefs e
  return (hashExpr64 (if names.isEmpty then e else normalizeNames names e)).run' {}

/-- Fold the type and proof-erased value of each referenced helper into its caller. -/
partial def helperHash (name : Name) : FingerprintM UInt64 := do
  if let some h := (← get).find? name then return h
  modify (·.insert name (hash `self))
  let info ← getConstInfo name
  let t ← exprHash info info.type
  let v ← match computation info with
    | some body => do exprHash info (← eraseProofs body)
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
def fingerprint (info : ConstantInfo) (user package visibility origin : String) : FingerprintM Json := do
  let mut ctors : Array (String × String) := #[]
  if let .inductInfo iv := info then
    for ctor in iv.ctors do
      let ci ← getConstInfo ctor
      ctors := ctors.push ((stableName ctor).toString, hexHash (← exprHash ci ci.type))
  let body ← (computation info).mapM fun v => do
    let value := (← read).initializers.getD info.name v
    return hexHash (← exprHash info (← eraseProofs value))
  let axioms := (← collectAxioms info.name).map ((·.toString) ∘ stableName)
  return Json.mkObj [
    ("userName", toJson user), ("package", toJson package),
    ("visibility", toJson visibility), ("origin", toJson origin), ("kind", toJson (kindOf info)),
    ("normalizedTypeHash", toJson (hexHash (← exprHash info info.type))), ("proofErasedValueHash", toJson body),
    ("constructorSignatures", toJson (ctors.qsort (·.1 < ·.1))), ("axioms", toJson (axioms.qsort (· < ·)))]

/-- Keep the generated congruence equations when a module hides its matcher's body.
The preservation manifest must account for the visibility change of each equation. -/
def hiddenMatcherEquation (env : Environment) (info : ConstantInfo) : Bool := Id.run do
  let .thmInfo thm := info | return false
  let .str matcher suffix := thm.name | return false
  return isPrivateName matcher && Meta.Match.isCongrEqnReservedNameSuffix suffix &&
    Meta.isMatcherCore env matcher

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
    unless publicDecl || source || hiddenMatcherEquation env info || (parentInductive? env info).any (hiddenInductive idx) ||
      hasOwnerPrefix (hiddenInductive idx) name do continue
    let user := ((← read).ids.getD name (stableName name)).toString
    unless publicDecl do
      if let some (other, mod) := privateNames[user]? then
        throwError "Private name {user} is ambiguous: {other.toString} in {mod} and {name.toString} in {owner}. Rename one declaration."
      privateNames := privateNames.insert user (name, owner)
    let vis := if publicDecl then "exported" else "private"
    let origin := if source then "authored" else "generated"
    let row ← fingerprint info user package vis origin
    result := result.push ([user, package, vis, origin, kindOf info], row.compress)
  return (result.qsort (·.1 < ·.1)).map (·.2)

/-- Reserved `--prefix` value selecting every module (use with `--package-modules` to bound ownership). -/
def allModulesPrefix : String := "*"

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
  let modulePrefix := if modPrefix == allModulesPrefix then Name.anonymous else modPrefix.toName
  let collect : MetaM (Array String) := do
    let names ← fingerprintNames env fun owner => modulePrefix.isPrefixOf owner && owned.all (·.contains owner)
    ((rows package modulePrefix roots owned).run names).run' {}
  let lines ← collect.run'.toIO'
    { fileName := output, fileMap := default, options := opts } { env }
  IO.FS.withFile output .write fun handle => lines.forM handle.putStrLn

/-- Accept a package label, module prefix (`*` selects every module; without `--package-modules`
that owns all imported modules), destination and either roots or a module list. -/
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
  IO.eprintln "Usage: --package LABEL --prefix (MODULE_PREFIX | *) --output PATH (ROOT_MODULE... | --package-modules PATH)"
  return 2
