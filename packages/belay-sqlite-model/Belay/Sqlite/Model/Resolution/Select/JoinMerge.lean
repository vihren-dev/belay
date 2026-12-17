module

import Belay.Sqlite.Model.Resolution.Select.JoinUsing
import Belay.Sqlite.Model.Resolution.Select.MergedLeft
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Resolution.Scope.Scope
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Resolution.Scope.ValueIssue
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! The join of one source to the sources before it ({lit}`ON`, {lit}`USING` and {lit}`NATURAL`;
ADR 0012, amendment 2, owner decision 1, and amendment 3; slices 4b and 4d). Each is its join with a generated
{lit}`ON` condition: for
each merged name {lit}`c`, {lit}`left.c = right.c`, where {lit}`left.c` is the left side
of {lit}`MergedLeft.lean`. The right column of each pair is merged
({name}`Belay.Sqlite.Model.ScopeSource.merged`), and the join's kind gives the
{name}`Belay.Sqlite.Model.MergeRule` of unqualified names. The condition is resolved from the
positions of the merged columns, with the comparison affinity that the same written
{lit}`ON` condition would have. -/

namespace Belay.Sqlite.Model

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
