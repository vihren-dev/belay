module

public import Belay.Sqlite.Model.Forms.Exec
public import Belay.Sqlite.Model.Query.Calm.PragmaRun

public section

set_option doc.verso true

/-! Collect resolved catalog positions from a query and its nested blocks
so execution can map their reads to physical database images. -/

namespace Belay.Sqlite.Model.Resolved

/-- A database lookup that can affect a query. Keep initial and current
positions separate even when their numbers are equal. -/
inductive QueryRead where
  /-- Read the shape and physical rows at a current catalog position. -/
  | current (position : Nat)
  /-- Read the shape and physical rows at a position in the initial catalog. -/
  | initial (position : Nat)
  /-- Read the full pragma result. It can depend on multiple tables. -/
  | pragma (rows : PragmaRows)
  deriving DecidableEq, Repr

/-- Return the direct dependency of a resolved source. A derived source
uses the common indexed query list. JSON iteration uses the current row
and expression context. Neither adds a direct database lookup. -/
@[expose] def Source.dependency : Source → Option QueryRead
  | .table i | .rowidTable i => some (.current i)
  | .initialTable i => some (.initial i)
  | .pragma rows => some (.pragma rows)
  | .each .. | .subquery .. => none

/-- Collect the direct reads of the root and every query in the resolved
index, including compound operands and queries reached from expressions.
Keep the full index even when a branch might skip one of its entries. -/
@[expose] def Query.dependencies (q : Query) (nested : List Query) : List QueryRead :=
  (q :: nested).flatMap fun query => query.sources.filterMap fun join => join.source.dependency

end Belay.Sqlite.Model.Resolved
