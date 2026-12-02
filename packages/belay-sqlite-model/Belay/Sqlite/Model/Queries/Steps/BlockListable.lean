import Belay.Sqlite.Model.Queries.Steps.GroupCertain
import Belay.Sqlite.Model.Schema.Dispatch.QueryFunctions
import Belay.Sqlite.Model.Queries.Evaluation.QueryWindow

set_option doc.verso true

/-!
# Whether a query block is listable

A query block is listable on its source rows ({lit}`Query.listableOn`, ADR 0035, D9) when its
window keeps no row ({lit}`Query.windowEmpty`), or when the records and the DISTINCT step give
one result for each valid choice. These are plain functions with no law. The listing law and the
link to the certainty tests of the steps are in {lit}`BlockListing.lean` and
{lit}`BlockListingDistinct.lean`.
-/

namespace Belay.Sqlite.Model.Resolved

/-- Whether the window of a query keeps no row with the values of the context: the bound
{lit}`LIMIT` ({name}`Query.boundLimit`) is 0. This holds for {lit}`LIMIT 0` and for
{lit}`LIMIT ?` with the value 0. SQLite then does not read the {lit}`OFFSET`. -/
def Query.windowEmpty (context : EvalContext) (query : Query) : Bool :=
  query.boundLimit context.parameters == some (some 0)

/-- Whether a query block is listable on the source rows {lit}`rows` (ADR 0035, D9): the window
keeps no row with the values of the context ({name}`Query.windowEmpty`), or the records are the
same for each valid choice ({name}`Query.headCertain`, the test of {lit}`Query.headTest`) and
the DISTINCT test of the evaluator ({name}`Query.distinctRecordsCertain`, the test of the DISTINCT
step on the sample records) is true. The tie groups and a window that
keeps rows are not tested. For example, {lit}`SELECT group_concat(v) FROM t LIMIT 0` is listable
on each rows. For a compound query, the test reads only the fields of the block. -/
def Query.listableOn (context : EvalContext) (query : Query) (rows : List (List Value)) : Bool :=
  query.windowEmpty context ||
    (query.headCertain context rows && query.distinctRecordsCertain context rows)

/-- Whether a query block is listable over a database: it is listable on the source rows that
{name}`Query.source` gives ({name}`Query.listableOn`). It is {lean}`false` when
{name}`Query.source` gives {lean}`(none : Option SourceRows)`. {lit}`initial` is the database
that the sources of the initial origin read; use {lean}`(none : Option Database)` outside a
two-state observation. -/
def Query.listable (context : EvalContext) (query : Query) (database : Database)
    (initial : Option Database := none) : Bool :=
  match query.source context database initial with
  | some source => query.listableOn context source.rows
  | none => false

end Belay.Sqlite.Model.Resolved
