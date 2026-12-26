module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Bindings
public import Belay.Sqlite.Model.Resolution.Select.DerivedColumns
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Write.Assignments

public section

set_option doc.verso true

/-! Schema inference for CREATE TABLE AS SELECT in SQLite 3.51.0. -/

namespace Belay.Sqlite.Model

/-- SQLite ignores these probability hints when it takes the new
column name from the first argument of a call. -/
private def probabilityHints : List String := ["likely", "unlikely", "likelihood"]

/-- SQLite's {lit}`sqlite3ColumnsFromExprList` sees a resolved column through
COLLATE and probability hints. For other expressions the caller keeps the
original expression text, including any wrappers. -/
private def materializedColumnName (scope : Scope) : Syntax.Expr → Option String
  | .collate operand _ => materializedColumnName scope operand
  | .call name (first :: _) =>
    if probabilityHints.contains (normalizeIdentifier name) then
      materializedColumnName scope first
    else none
  | value@(.identifier ..) | value@(.qualified ..) => definedName scope value
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .negate _ | .positive _
  | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call _ [] | .arithmetic ..
  | .cast .. | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf ..
  | .concatenate .. | .raise .. => none

/-- The names of a resolved term before disambiguation. Pass its expanded
output names and the scope and shapes used by {name}`resultSourceColumns`.
Only the scope affects the names. A star keeps each output name. An alias
takes precedence over column spelling. For example, {lit}`x COLLATE NOCASE`
from a table with column {lit}`X` gives {lit}`X`. Even an alias of {lit}`true`
or {lit}`false` gives a positional name such as {lit}`column2`. -/
def materializedNames (scope : Scope) (_shapes : SubqueryShapes) (written : List Syntax.ResultColumn)
    (names : List String) : List String :=
  let overrides : List (Option String) := written.flatMap fun
    | .star => scope.visible.map fun _ => none
    | .sourceStar source => ((scope.starColumns? source).getD []).map fun _ => none
    | .expression value alias _ => [(alias.map (·.text)).orElse fun _ => materializedColumnName scope value]
  (overrides.zip names).mapIdx fun index (overrideName, resolved) =>
    let name := overrideName.getD resolved
    if booleanKeywordName (Identifier.ofString name) then s!"column{index + 1}" else name

/-- A fresh column has the normalized type, BINARY collation and no constraints.
FLEXNUM writes use a NUM declaration. Both BLOB and absent affinity omit the
type altogether, even when the source has a declared type. -/
private def materializedColumn (name : String) (source : DerivedColumn) : CatalogColumn :=
  let declaredType := if source.flexibleNumeric then some "NUM"
    else if source.affinity == some .blob then none else normalizedTypeName source.affinity
  { name := Identifier.ofString name, declaredType }

/-- A plain rowid table and the per-column FLEXNUM flags for its initial
population. Use {name}`materializedNames` when constructing the source columns
and combine compound terms with {name}`compoundSourceColumns` before this step.
For example, two columns named {lit}`x` give {lit}`x` and {lit}`x:1`. The
result is absent when {name}`uniqueColumnName` exhausts SQLite's deterministic
suffixes and the next name depends on a random draw. -/
def materializedColumns (columns : List DerivedColumn) : Option (CatalogTable × List Bool) := do
  let names ← columns.foldlM (fun taken column => do
    let name ← uniqueColumnName taken column.name
    pure (taken ++ [name])) []
  let table : CatalogTable := { columns := List.zipWith materializedColumn names columns }
  pure (table, columns.map (·.flexibleNumeric))

end Belay.Sqlite.Model
