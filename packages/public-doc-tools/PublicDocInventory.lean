import Lean
import PublicDocSyntax

/-! Read direct compiler documentation and original source selections for the imported public API. -/

open Lean PublicDocInventory

/-- Find a module's source file: directly below the root, as for a test fixture, or in one of the
Lean packages in the root's `packages` folder, as for the verifier library and the model. -/
def findSource (root relative : System.FilePath) : IO (Option System.FilePath) := do
  let packages := root / "packages"
  let packageRoots ← if ← packages.isDir then
      pure <| (← packages.readDir).map (·.path) |>.qsort (·.toString < ·.toString)
    else pure #[]
  (#[root] ++ packageRoots).map (· / relative) |>.findM? (·.pathExists)

/-- Keep each kernel constant kind visible, including compiler-created recursors. -/
def constantKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- Preserve compiler source locations without applying recursor-to-parent fallback. -/
def sourceSelection (range : DeclarationRange) : Json :=
  toJson #[range.pos.line - 1, range.charUtf16, range.endPos.line - 1, range.endCharUtf16]

/-- Read this declaration's own docstring; inherited or builtin documentation cannot fill a gap. -/
def constantMetadata (env : Environment) (info : ConstantInfo) : Json :=
  let name := info.name
  let verso := versoDocStringExt.find? (level := .server) env name |>.isSome
  let markdown := docStringExt.find? (level := .server) env name |>.isSome
  let ranges := declRangeExt.find? (level := .server) env name
  Json.mkObj [
    ("name", toJson name.toString), ("kind", toJson (constantKind info)),
    ("private", toJson (isPrivateName name)),
    ("instance", toJson (Meta.isInstanceCore env name)),
    ("documented", toJson (verso || markdown)), ("verso", toJson verso),
    ("selection", ranges.map (sourceSelection ·.selectionRange) |>.getD Json.null),
    ("range", ranges.map (sourceSelection ·.range) |>.getD Json.null),
    ("compiler_recursion_helper", toJson (isAuxRecursor env name || isNoConfusion env name))]

/-- Follow public imports from the entry. The compiler stores each dependency before its importers. -/
def exportedModules (env : Environment) (entry : Name) : NameSet := Id.run do
  let mut exported := ({} : NameSet).insert entry
  for index in (List.range env.header.modules.size).reverse do
    if exported.contains env.header.modules[index]!.module then
      for dep in env.header.moduleData[index]!.imports do
        if dep.isExported then
          exported := exported.insert dep.module
  return exported

/-- Obtain module sources from the compiled import closure, rather than a fixed module-name list. -/
unsafe def readModules (root : System.FilePath) (entry : Name) : IO (Array Json) := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := entry }] {} (loadExts := true)
  let exported := exportedModules env entry
  let mut constantsByModule : Array (Array ConstantInfo) := Array.replicate env.header.moduleNames.size #[]
  for (name, info) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      constantsByModule := constantsByModule.modify index.toNat (·.push info)
  let mut modules := #[]
  for index in [:env.header.moduleNames.size] do
    let name := env.header.moduleNames[index]!
    let relative := System.FilePath.mk ("/".intercalate (name.components.map (·.toString))) |>.addExtension "lean"
    if let some path ← findSource root relative then
      let declarations ← readSourceDeclarators env path
      let ilean ← (← searchPathRef.get).findModuleWithExt "ilean" name
      let some ilean := ilean
        | throw <| IO.userError s!"Compiler references are missing for {name}; build the public library first"
      let constants := constantsByModule[index]!.map (constantMetadata env)
      let checkedDocs := (getVersoModuleDoc? env name).getD #[] |>.map
        (sourceSelection ·.declarationRange)
      modules := modules.push <| Json.mkObj [
        ("module", toJson name.toString), ("exported", toJson (exported.contains name)),
        ("source", toJson path.toString),
        ("references", toJson ilean.toString), ("declarators", toJson declarations),
        ("checked_module_documentation_ranges", toJson checkedDocs),
        ("constants", toJson constants)]
  if modules.isEmpty then
    throw <| IO.userError s!"Public module {entry} has no sources under {root}; supply its source directory"
  return modules

/-- Emit an inventory input from the exact compiled modules and their source files. -/
unsafe def main (arguments : List String) : IO UInt32 := do
  match arguments with
  | [root, entry, output] =>
    let modules ← readModules root entry.toName
    IO.FS.writeFile output <| (Json.mkObj [
      ("lean_version", toJson Lean.versionString), ("entry", toJson entry),
      ("modules", toJson modules)]).pretty
    return 0
  | _ =>
    IO.eprintln "Documentation inventory needs SOURCE_ROOT ENTRY_MODULE OUTPUT; build the library and supply these arguments"
    return 2
