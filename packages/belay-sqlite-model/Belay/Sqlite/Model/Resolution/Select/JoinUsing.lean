module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Bindings
public import Belay.Sqlite.Model.Resolution.Scope.Errors
public import Belay.Sqlite.Model.Resolution.Scope.NameTrace
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Resolution.Select.QueryAffinity
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Scope.Context

public section

set_option doc.verso true

/-! The operands of unqualified names over a scope with merged columns (ADR 0012,
amendment 3; slice 4d): a name that reads one column is that column with its affinity,
and a name that reads several, after full joins, is their coalesce, which has no
affinity, as in SQLite. -/

namespace Belay.Sqlite.Model

/-- The coalesce of the columns at the positions, in order: the first column that is not
NULL. One position is that column; no position, which {name}`Scope.resolveName` never
gives, is NULL. -/
def coalesceColumns : List Nat → Resolved.Expr
  | [] => .literal .null
  | [position] => .column position
  | position :: rest => .coalesce (.column position) (coalesceColumns rest)

/-- The operand of a name that reads the columns at the positions
({name}`NameResolution.found`): one column with its affinity, except a cell of a trigger's
{lit}`NEW` or {lit}`OLD` row ({name}`Scope.triggerCell`), which has no affinity, as in SQLite
(ADR 0018, D5); or the coalesce of several with no affinity. -/
def Scope.nameOperand (scope : Scope) : List Nat → Operand
  | [position] => (.column position,
      if scope.triggerCell position then none else scope.affinityAt position)
  | reads => (coalesceColumns reads, none)

/-- The operand of a name in an expression that reads the columns at the positions
({name}`Scope.nameOperand`), or the restriction {name}`RestrictionKind.tableFunction` when it
reads an argument column of a table-valued pragma ({name}`Scope.argumentCell`): SQLite passes a
condition on such a column to the pragma, which changes the rows. -/
def Scope.nameRead (scope : Scope) (reads : List Nat) : Except ValueIssue Operand :=
  if reads.any scope.argumentCell then .error (.restriction [] .tableFunction) else .ok (scope.nameOperand reads)

/-- The index of the source whose cells hold the position of the concatenated row; the
number of sources for a position after the last cell. -/
def Scope.sourceOf (scope : Scope) (position : Nat) : Nat :=
  (scope.findIdx? fun source => position < source.offset + source.columns.length).getD scope.length

/-- The operand of the column at the position in the expansion of {lit}`*` or
{lit}`x.*`, as SQLite expands it (checked on native 3.51.0): when the column's source is
to the left of a right or full join and a later join merges the column's name, the
expansion is the unqualified name ({name}`Scope.resolveName`), so the column shows the
right column or the coalesce of a merged pair; otherwise the qualified name of the column
({name}`Scope.resolveQualified`), which is the column itself unless two sources have the
name, and then SQLite's {lit}`ambiguous column name: main.x.c` for a column that no join
merged. -/
def Scope.starOperand (scope : Scope) (position : Nat) (column : CatalogColumn) : Except ValueIssue Operand :=
  let index := scope.sourceOf position
  let later := (scope.drop (index + 1)).filter (·.namesVisible)
  let rightAfter := later.any fun source => source.mergeRule != .keepLeft
  let mergedLater := later.any fun source => (columnPosition source.columns column.name).any (source.merged.contains ·)
  if rightAfter && mergedLater then match scope.resolveName column.name with
    | .found _ reads => .ok (scope.nameOperand reads)
    | .missing | .ambiguous => .ok (scope.nameOperand [position])
  else
    let name := (scope[index]?.map (·.name)).getD default
    match scope.resolveQualified name column.name with
    | .found _ reads => .ok (scope.nameOperand reads)
    | .missing => .ok (scope.nameOperand [position])
    | .ambiguous => .error (.prepare (.ambiguousColumn ⟨bytes! "main." ++ name.bytes ++ [46] ++ column.name.bytes⟩))

/-! The left side of the equality of a {lit}`USING` or {lit}`NATURAL` join (ADR 0012,
amendments 2 and 3; ADR 0013, D5). Without right and full joins in the {lit}`FROM`, it is the left-most
left column of the name (slice 4b). With one anywhere, also after the join, SQLite
compares the coalesce of every left column of the name, and requires every left table
after the first with the name to merge it by its own join, else
{lit}`ambiguous reference to a in USING()` (slice 4d, checked on native 3.51.0). -/

/-- Every column of the folded name in a source with visible names, in order: the source's name, the
column's name as declared, and whether the source's join merged it. -/
def Scope.namedColumns (scope : Scope) (name : Identifier) : List (Identifier × Identifier × Bool) :=
  (scope.filter (·.namesVisible)).filterMap fun source => (columnPosition source.columns name).bind fun index =>
    source.columns[index]?.map fun column => (source.name, column.name, source.merged.contains index)

/-- Whether every left column of the folded name after the first is merged by its own source's
join. SQLite checks it when the {lit}`FROM` has a right or full join. -/
def Scope.usingUnambiguous (left : Scope) (name : Identifier) : Bool :=
  ((left.namedColumns name).drop 1).all (·.2.2)

/-- A merged name, as written, when every left column of the name after the first is
merged by its own source's join ({name}`Scope.usingUnambiguous`); else SQLite's
{name}`ExprError.ambiguousUsingReference`. -/
def usingReferenceChecked (left : Scope) (name : Identifier) : Except ValueIssue Identifier :=
  if left.usingUnambiguous name then .ok name
  else .error (.prepare (.ambiguousUsingReference name))

/-- The positions in the joined row of the scope of every column of the folded name in a visible source, in
order. -/
def Scope.namedPositions (scope : Scope) (name : Identifier) : List Nat :=
  (scope.filter (·.namesVisible)).flatMap fun source => ((columnPosition source.columns name).map (source.offset + ·)).toList

/-- Whether a source with visible names has a column of the folded name. -/
def Scope.hasColumn (scope : Scope) (name : Identifier) : Bool :=
  !(scope.namedPositions name).isEmpty

/-- The left side of the equality of a merged name, resolved, with its affinity
({name}`Scope.nameOperand`): with {lit}`coalesced` (a right or full join in the
{lit}`FROM`), every left column of the name, so their coalesce when there are several;
else the left-most left column. None when the left input has no column of the name. -/
def mergedLeft (coalesced : Bool) (left : Scope) (name : Identifier) : Option Operand :=
  match left.namedPositions name with
  | [] => none
  | first :: rest => some (left.nameOperand (if coalesced then first :: rest else [first]))

/-- The collation of the equality of a merged name: that of the left-most left column of
the name, BINARY when the left input has none. SQLite gives a coalesce of the left
columns the collation of its first argument, and a column always has a collation, so the
column of the joined source never decides it (checked on native 3.51.0). -/
def Scope.namedCollation (scope : Scope) (name : Identifier) : Collation :=
  ((scope.find? fun source => source.namesVisible && (columnPosition source.columns name).isSome).bind fun source =>
    (columnPosition source.columns name).bind fun index => source.columns[index]?.map (·.collation)).getD .binary

/-! {lit}`USING` and {lit}`NATURAL` joins (ADR 0012, amendment 2, owner decision 1, and
amendment 3; slices 4b and 4d): the names that a join merges. The name trace holds one occurrence
for each name of {lit}`USING`, at child 3 of its join, in the order of the list. -/

/-- The occurrence of a name of {lit}`USING` at {lit}`path`. -/
def usingOccurrence (path : List Nat) (name : Identifier) (result : NameResult) : NameOccurrence :=
  { path, role := .columnReference, name := some name, result }

/-- The columns that a name of {lit}`USING` binds: the left-most column of the left input with the
name (every column of it when {lit}`coalesced`) and the column of the joined source, which is at
{lit}`rightIndex` among the sources of its {lit}`FROM`. -/
def usingBindings (coalesced : Bool) (left : Scope) (right : ScopeSource) (rightIndex : Nat) (name : Identifier) :
    List Binding :=
  let positions := left.namedPositions name
  left.bindingsAt (if coalesced then positions else positions.take 1) ++
    ((columnPosition right.columns name).bind fun index =>
      right.columns[index]?.map (right.binding rightIndex index)).toList

/-- The columns of the joined source that the left input also has: the names that {lit}`USING`
may list. -/
def usingCandidates (left : Scope) (right : ScopeSource) (rightIndex : Nat) : List Candidate :=
  right.candidates rightIndex fun index => (right.columns[index]?.map (left.hasColumn ·.name)).getD false

/-- A name of {lit}`USING`, as written, when it names a column of the joined source and of
the left input; else SQLite's {name}`ExprError.joinUsingColumn`. With
{lit}`coalesced` (a right or full join in the {lit}`FROM`), the name must then be unambiguous
({name}`usingReferenceChecked`). The name is recorded at {lit}`path` with the columns that it binds, or
with the candidates that it could have been; {lit}`rightIndex` is the position of the joined source. -/
def usingNameCheckedTraced (coalesced : Bool) (left : Scope) (right : ScopeSource) (name : Identifier)
    (path : List Nat := []) (rightIndex : Nat := 0) : Traced ValueIssue Identifier :=
  if (columnPosition right.columns name).isSome && left.hasColumn name then
    if coalesced then
      if left.usingUnambiguous name then do
        Traced.record (usingOccurrence path name (.found (usingBindings coalesced left right rightIndex name)))
        pure name
      else do
        Traced.record (usingOccurrence path name
          (.ambiguous ((left.bindingsAt (left.namedPositions name)).map .column)))
        throw (.prepare (.ambiguousUsingReference name))
    else do
      Traced.record (usingOccurrence path name (.found (usingBindings coalesced left right rightIndex name)))
      pure name
  else do
    Traced.record (usingOccurrence path name (.missing .error (usingCandidates left right rightIndex)))
    throw (.prepare (.joinUsingColumn name))

/-- A name of {lit}`USING`: {name}`usingNameCheckedTraced` without its trace. -/
def usingNameChecked (coalesced : Bool) (left : Scope) (right : ScopeSource) (name : Identifier) :
    Except ValueIssue Identifier :=
  (usingNameCheckedTraced coalesced left right name).drop

/-- The names that a join merges, as written: for {lit}`NATURAL`, every column of the
joined source whose name also names a column of the left input, in the joined table's
order; for {lit}`USING`, its names, each of which must name a column of both
({name}`ExprError.joinUsingColumn` otherwise). With {lit}`coalesced`, each name must
also pass {name}`usingReferenceChecked`, in order. None for a join with neither, and
SQLite's {name}`ExprError.naturalJoinCondition` for {lit}`NATURAL` with {lit}`ON` or
{lit}`USING`. The names of {lit}`USING` are recorded at child 3 of the join at {lit}`item`; the names of
{lit}`NATURAL` are not written, so they have no occurrence. -/
def mergedNamesTraced (coalesced : Bool) (left : Scope) (right : ScopeSource) (natural : Bool) (join : Syntax.Join)
    (item : Nat := 0) (rightIndex : Nat := 0) : Traced ValueIssue (Option (List Identifier)) :=
  if natural then
    if join.condition.isSome || join.usingColumns.isSome then throw (.prepare .naturalJoinCondition)
    else
      let names := right.columns.filterMap fun column => if left.hasColumn column.name then some column.name else none
      if coalesced then Traced.lift ((names.mapM (usingReferenceChecked left)).map some) else pure (some names)
  else match join.usingColumns with
    | none => pure none
    | some names => do
      pure (some (← resolveAllTraced (fun position name =>
        usingNameCheckedTraced coalesced left right name [2, item, 3, position] rightIndex) names))

/-- The names that a join merges: {name}`mergedNamesTraced` without its trace. -/
def mergedNames (coalesced : Bool) (left : Scope) (right : ScopeSource) (natural : Bool) (join : Syntax.Join) :
    Except ValueIssue (Option (List Identifier)) :=
  (mergedNamesTraced coalesced left right natural join).drop

/-! The join of one source to the sources before it ({lit}`ON`, {lit}`USING` and {lit}`NATURAL`;
ADR 0012, amendment 2, owner decision 1, and amendment 3; slices 4b and 4d). Each is its join with a generated
{lit}`ON` condition: for
each merged name {lit}`c`, {lit}`left.c = right.c`, where {lit}`left.c` is the value of the matching column in the left input. The right column
of each pair is merged
({name}`Belay.Sqlite.Model.ScopeSource.merged`), and the join's kind gives the
{name}`Belay.Sqlite.Model.MergeRule` of unqualified names. The condition is resolved from the
positions of the merged columns, with the comparison affinity that the same written
{lit}`ON` condition would have. -/

/-- The condition of a join before the written {lit}`ON` condition resolves: none, the
written condition with the path of its issues, or the condition of the merged names of
{lit}`USING` or {lit}`NATURAL`, which is resolved already. -/
inductive JoinCondition where
  /-- No condition: a cross join. -/
  | none
  /-- The written {lit}`ON` condition, with the path of its issues. -/
  | written (path : List Nat) (term : Syntax.Expr)
  /-- The resolved condition of the merged names ({lit}`mergedCondition`). -/
  | merged (condition : Resolved.Expr)

/-- The written {lit}`ON` condition of the join at {lit}`item`, at child 2. -/
def JoinCondition.ofWritten (item : Nat) : Option Syntax.Expr → JoinCondition
  | Option.none => .none
  | some term => .written [2, item, 2] term

/-- The condition of the merged names, or none for no name. -/
def JoinCondition.ofMerged : Option Resolved.Expr → JoinCondition
  | Option.none => .none
  | some condition => .merged condition

/-- The condition of the merged names, resolved: the conjunction, in order, of
{lit}`left = right.c` for each name {lit}`c`, with the left side of {name}`mergedLeft` and
the column of the joined source at its offset ({name}`ScopeSource.offset`), compared with their affinity
({name}`comparisonAffinity`) and the collation of the left side
({name}`Scope.namedCollation`); none for no name, which is a cross join. It is the condition
that SQLite generates, so it has the comparison rules of a written {lit}`ON` condition. -/
def mergedCondition (coalesced : Bool) (left : Scope) (right : ScopeSource) (names : List Identifier) :
    Option Resolved.Expr :=
  let equalities := names.filterMap fun name => do
    let (leftSide, affinity) ← mergedLeft coalesced left name
    let index ← columnPosition right.columns name
    some (Resolved.Expr.compare .eq (comparisonAffinity affinity (right.columnAffinity index)) leftSide
      (.column (right.offset + index)) (left.namedCollation name))
  match equalities with
  | [] => none
  | first :: rest => some (rest.foldl .and first)

/-- The joined source with its merged columns and the merge rule of its join, with the names of {lit}`USING` recorded (see {name}`mergedNamesTraced`), which also
tells later expansions of {lit}`*` whether a right or full join follows, and the
join's condition: the written {lit}`ON` condition at child 2, or the condition of the merged
names ({name}`mergedCondition`) for {lit}`USING` and {lit}`NATURAL`. A merged name of an
argument column of a table-valued pragma on the left ({name}`Scope.argumentCell`) is the
restriction {name}`RestrictionKind.tableFunction`, as a name of it in an expression is. The left
input is every earlier source; {lit}`coalesced` says whether the {lit}`FROM` has a right or full
join; {lit}`item` is the join's position. -/
def mergeJoinTraced (left : Scope) (right : ScopeSource) (natural coalesced : Bool) (rule : MergeRule) (item : Nat)
    (join : Syntax.Join) : Traced ValueIssue (ScopeSource × JoinCondition) := do
  match ← mergedNamesTraced coalesced left right natural join item (item + 1) with
  | none => pure ({ right with mergeRule := rule }, .ofWritten item join.condition)
  | some names =>
    if names.any fun name => (left.namedPositions name).any left.argumentCell then
      throw (.restriction [2, item] .tableFunction) else
    let merged := names.filterMap (columnPosition right.columns ·)
    pure ({ right with merged, mergeRule := rule }, .ofMerged (mergedCondition coalesced left right names))

/-- The joined source and the condition of its join: {name}`mergeJoinTraced` without its trace. -/
def mergeJoin (left : Scope) (right : ScopeSource) (natural coalesced : Bool) (rule : MergeRule) (item : Nat)
    (join : Syntax.Join) : Except ValueIssue (ScopeSource × JoinCondition) :=
  (mergeJoinTraced left right natural coalesced rule item join).drop

end Belay.Sqlite.Model
