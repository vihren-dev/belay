import Belay.Sqlite.Syntax.FileLayout
import Belay.Sqlite.Syntax.SourceRecord

set_option doc.verso true

/-! Resolve SQL files within the owning package and retain their text and relative
path so diagnostics can point to the source of each statement. -/

namespace Belay.Sqlite
open Lean System

/-- SQL read from the package that owns a Lean source file. Keep the relative path and
package identity in compiled records; the root is only for current file access and must
never be serialized, because it is specific to this machine and checkout. -/
structure SqlFileSource where
  /-- The compiler's package identity, including its native symbol disambiguation. -/
  package : PkgId
  /-- The directory the file was read from: the discovered package directory, or the
  explicit root of {lit}`readSqlFileSourceAtRoot`. -/
  root : FilePath
  /-- The SQL path relative to that package directory. -/
  path : FilePath
  /-- The unchanged file text, including comments and original line endings. -/
  text : String

/-- Decode the package directories recorded by pinned Lake's manifest. Dependency names
may be aliases, so their explicit directories establish the source association. The root
entry has no directory field and is selected by its compiler package identity. -/
private def manifestPackageRoots (directory : FilePath) (package : PkgId)
    (manifest : Json) : Except String (Array FilePath) := do
  let mut roots := #[]
  if (← manifest.getObjValAs? String "name") == package then
    roots := roots.push directory
  for entry in ← manifest.getObjValAs? (Array Json) "packages" do
    let root ← (do
      match ← entry.getObjValAs? String "type" with
      | "path" => return directory / (← entry.getObjValAs? String "dir")
      | "git" =>
        let packages ← manifest.getObjValAs? String "packagesDir"
        let name ← entry.getObjValAs? String "name"
        let root := directory / packages / name
        return match entry.getObjValAs? String "subDir" with
          | .ok subDir => root / subDir
          | .error _ => root
      | kind => throw s!"unsupported package source {kind}" : Except String FilePath)
    roots := roots.push root
  return roots

/-- Add each ancestor once. Source and workspace search paths can share many ancestors. -/
private def addAncestors (directories : Array FilePath) (start : FilePath) : Array FilePath := Id.run do
  let mut result := directories
  let mut directory := some start
  while let some current := directory do
    if !result.contains current then result := result.push current
    directory := current.parent
  return result

/-- A manifest candidate owns this source only when the source is below its real directory. -/
private def containsSource (root source : FilePath) : Bool :=
  root.components.isPrefixOf source.components

/-- Find the package of a Lean source from existing Lake manifests and the compiler's
package identity. Search the source, workspace and source-search-path ancestors; resolve
manifest dependency paths relative to their workspace. A nested unrelated lakefile cannot
change the root. Missing or ambiguous metadata gives an error instead of guessing a root. -/
def sqlPackageRoot (leanFile : FilePath) (package : PkgId) : IO FilePath := do
  let source ← IO.FS.realPath leanFile
  let mut directories := addAncestors #[] (source.parent.getD source)
  directories := addAncestors directories (← IO.currentDir)
  for path in SearchPath.parse ((← IO.getEnv "LEAN_SRC_PATH").getD "") do
    if ← path.pathExists then
      directories := addAncestors directories (← IO.FS.realPath path)
  let mut roots : Array FilePath := #[]
  for directory in directories do
    let path := directory / "lake-manifest.json"
    if !(← path.pathExists) then continue
    let text ← IO.FS.readFile path
    let candidates ← match Json.parse text >>= manifestPackageRoots directory package with
      | .ok candidates => pure candidates
      | .error error => throw <| IO.userError s!"cannot read package metadata {path}: {error}; run lake update"
    for candidate in candidates do
      if !(← candidate.pathExists) then continue
      let root ← IO.FS.realPath candidate
      if containsSource root source && !roots.contains root then roots := roots.push root
  match roots.toList with
  | [root] => return root
  | [] => throw <| IO.userError s!"cannot find the package {package} of {leanFile}; compile with lake build and keep its package manifest available, or set belay.sql.packageRoot to the package directory relative to the Lean file's directory"
  | _ => throw <| IO.userError s!"ambiguous package roots for {leanFile}: {roots}; set belay.sql.packageRoot to the intended directory, written relative to the Lean file's directory"

/-- Read a package-relative SQL file below an explicit package root. This is the primitive
beneath automatic discovery and the {lit}`belay.sql.packageRoot` option. The root controls
current file access only: the compiled identity is the supplied package and the relative
path. Absolute paths and paths that leave the root are errors, so that an identity cannot
name a machine-specific location. The SQL text is unchanged. -/
def readSqlFileSourceAtRoot (root : FilePath) (package : PkgId) (path : FilePath) : IO SqlFileSource := do
  if path.isAbsolute then
    throw <| IO.userError s!"SQL path {path} is absolute; use a path relative to the package"
  let relative := path.normalize
  if relative.components.contains ".." then
    throw <| IO.userError s!"SQL path {path} leaves the package; use a path below the package root"
  unless ← root.isDir do
    throw <| IO.userError s!"the SQL package root {root} is not a directory; correct the root, or set belay.sql.packageRoot to the package directory relative to the Lean file's directory"
  let root ← IO.FS.realPath root
  let text ← try IO.FS.readFile (root / relative)
    catch error => throw <| IO.userError s!"cannot read SQL file {path} in package {root}: {error}; check that the path is relative to the package root and that the file exists and is readable"
  return { package, root, path := relative, text }

/-- Read a package-relative SQL file for the supplied Lean source and compiler package, using
the root that {name}`sqlPackageRoot` discovers. Use the caller's package identity, not the
Belay dependency's identity. -/
def readSqlFileSource (leanFile : FilePath) (package : PkgId) (path : FilePath) : IO SqlFileSource := do
  readSqlFileSourceAtRoot (← sqlPackageRoot leanFile package) package path

open Lean

/-- The SQL path with the one-based line and character column of a UTF-8 byte offset of the file.
The parser counts bytes, while Lean's file map counts Unicode characters; CRLF line ends count
as one line end. -/
def SqlFileSource.location (source : SqlFileSource) (offset : Nat) : String :=
  let position := (FileMap.ofString source.text).toPosition ⟨min offset source.text.utf8ByteSize⟩
  s!"{source.path}:{position.line}:{position.column + 1}"

/-- Render an external SQL diagnostic with its original location. The Lean form remains the
diagnostic's own location, while this message identifies the SQL file and entry. -/
def SqlFileSource.diagnostic (source : SqlFileSource) (diagnostic : Diagnostic)
    (entry : Option String := none) : String :=
  let statement := entry.map (fun name => s!"in statement `{name}`: ") |>.getD ""
  s!"{source.location diagnostic.start}: {statement}{diagnostic.message}"

/-- Render a selection problem: at its range in the file when it has one, else for the whole
file. The Lean form stays the diagnostic's location, as for {name}`SqlFileSource.diagnostic`. -/
def SqlFileSource.problem (source : SqlFileSource) (problem : FileProblem) (entry : Option String := none) : String :=
  match problem.range with
  | some (start, stop) => source.diagnostic { start, stop, message := problem.message } entry
  | none => s!"{source.path}: {problem.message}"

/-- Whether the byte can be part of a dotted SQL word. -/
private def isWordByte (byte : UInt8) : Bool :=
  (48 ≤ byte && byte ≤ 57) || (65 ≤ byte && byte ≤ 90) || (97 ≤ byte && byte ≤ 122) || byte == 95 || byte == 46

/-- An explanation for a parser refusal at a byte offset when the text there is syntax of another
tool: a sqlite3 shell dot command such as {lit}`.mode csv` at the start of a line, or a sqlc macro
such as {lit}`sqlc.arg(id)`. Both are refused by SQLite's grammar and need conversion to SQL.
Quoted text and comments never refuse, so they are never explained this way. -/
def toolSyntaxHint (bytes : ByteArray) (offset : Nat) : Option String := Id.run do
  let mut lineStart := offset
  while lineStart > 0 && bytes[lineStart - 1]! != 10 do lineStart := lineStart - 1
  while lineStart < offset && (bytes[lineStart]! == 32 || bytes[lineStart]! == 9 || bytes[lineStart]! == 13) do
    lineStart := lineStart + 1
  if lineStart == offset && bytes[offset]? == some 46 && (bytes[offset + 1]?.any fun byte =>
      (65 ≤ byte && byte ≤ 90) || (97 ≤ byte && byte ≤ 122)) then
    return some "this is a sqlite3 shell dot command, not SQL; remove it from the file or run it outside the file"
  let mut wordStart := offset
  while wordStart > 0 && isWordByte bytes[wordStart - 1]! do wordStart := wordStart - 1
  let word := String.fromUTF8? (bytes.extract wordStart offset) |>.getD ""
  if word.startsWith "sqlc." then
    return some s!"{word} is sqlc macro syntax, not SQLite; convert it to a parameter such as :name or @name before use"
  return none

open Lean System

/-- The {lit}`belay.sql.packageRoot` option. The empty default keeps automatic discovery. A
nonempty value is a path relative to the directory of the Lean source file, for nested Lake
projects whose package ownership discovery cannot decide. It selects where SQL files are read
now. A compiled record keeps the package, the relative path and, for an explicit root, the option
value with its module, never an absolute path. -/
initialize sqlPackageRootOption : Lean.Option String ←
  Lean.Option.register `belay.sql.packageRoot
    { defValue := "", descr := "package directory for sql_file, relative to the Lean file's directory; empty discovers it" }

/-- Resolve the option value against the Lean source's directory, not the compiler's working
directory. Absolute values and values that do not name an existing directory are errors,
because a machine-specific root would not survive relocation. -/
def sqlOverrideRoot (leanFile : FilePath) (override : String) : IO FilePath := do
  let path : FilePath := override
  if path.isAbsolute then
    throw <| IO.userError s!"belay.sql.packageRoot {override} is absolute; use a path relative to the Lean file's directory"
  let source ← IO.FS.realPath leanFile
  let root := (source.parent.getD ".") / path
  unless ← root.isDir do
    throw <| IO.userError s!"belay.sql.packageRoot {override} selects {root}, which is not a directory; set it to an existing directory, written relative to the Lean file's directory"
  return root

/-- The record of a use of a loaded file by the module that is being elaborated: its package, path
and text hash, the explicit root if the option is set, and the declaration that uses it. -/
def currentSqlSourceUse (source : SqlFileSource) (declaration : Option Name) : CoreM SqlSourceUse := do
  let override := sqlPackageRootOption.get (← getOptions)
  let module := (← getEnv).mainModule
  let rootOverride := if override.isEmpty then none else some ⟨module, override⟩
  return { package := source.package, path := source.path.toString, hash := sqlTextHash source.text,
           declaration, rootOverride }

/-- Load a SQL file at a Lean elaboration form. Lake supplies the owning package identity.
Without the option, existing Lake manifests associate the Lean filename with its package
directory; with it, the explicit root is read through {name}`readSqlFileSourceAtRoot`. Errors
point to the form, including a missing package setup when Lean was invoked without Lake's
module setup, because the compiled record needs the package identity in both modes. A
successful load adds a {name}`SqlSourceUse` to the module, with the declaration being elaborated. -/
def loadSqlFileSource (reference : Syntax) (path : FilePath) : Elab.Term.TermElabM SqlFileSource := do
  let some package := (← getEnv).getModulePackage?
    | throwErrorAt reference "SQL files need the owning package's module setup; compile with lake build or open the Lean file in its Lake project"
  let leanFile ← getFileName
  let override := sqlPackageRootOption.get (← getOptions)
  let source ← try
    if override.isEmpty then readSqlFileSource leanFile package path
    else readSqlFileSourceAtRoot (← sqlOverrideRoot leanFile override) package path
  catch error => throwErrorAt reference error.toMessageData
  let use ← currentSqlSourceUse source (← Elab.Term.getDeclName?)
  modifyEnv (recordSqlSourceUse · use)
  return source

end Belay.Sqlite
