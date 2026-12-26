module

public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.ExpressionRuns
public import Belay.Sqlite.Model.Query.Eval.NestedExecution
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Query.Calm.ExpressionAdmission
import Belay.Sqlite.Model.Query.Calm.NestedReadiness
import Belay.Sqlite.Model.Query.Calm.OperandReadiness
import Belay.Sqlite.Model.Query.Calm.QueryReadiness
import Belay.Sqlite.Model.Query.Eval.NestedQuery
import Belay.Sqlite.Model.Query.Eval.PossibleSources
import Belay.Sqlite.Model.Query.Steps.BlockCertainty
import Belay.Sqlite.Model.Query.Steps.ExpressionListings
import Belay.Sqlite.Model.Query.Steps.NestedCertificate
import Belay.Sqlite.Model.Query.Steps.NestedCheck

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

namespace Resolved

open Bags

/-- The extra answer for a linked SELECT. A refusal overrides the present run. A definite
error or result applies when the present evaluator has no answer. A successful result
keeps the sample rows for prediction and the optional list of canonical rankings for the
public output. -/
inductive NestedAnswer where
  /-- A choice can affect the ending. -/
  | refused
  /-- The sum exceeds the integer range. -/
  | overflow
  /-- The window value is not an integer. -/
  | mismatch
  /-- A scalar function fails. -/
  | function
  /-- The sample succeeded. An absent list calls for a permitted output. -/
  | rows (sample : NestedResult) (listed : Option (List (Ranked (List Value))))

/-- The block evaluator already handles a SELECT without linked sources or DISTINCT
when its subqueries pass the fallible-call check. An empty subquery list always uses
the block evaluator. -/
def Query.usesBlock (q : Query) (subs : List Query) : Bool :=
  subs.isEmpty || (q.childIndices.isEmpty && (q.distinct.isNone || q.sources.isEmpty) &&
    subqueriesPlain (q.nestedSubqueries subs))

/-- The records of the block are the same for every order of its input rows: the block has
no aggregate, GROUP BY or DISTINCT. For example, {lit}`SELECT x FROM t ORDER BY x LIMIT 2`
passes and {lit}`SELECT group_concat(x) FROM t` fails. -/
def Query.ignoresRowOrder (q : Query) : Bool :=
  !q.aggregate && q.groupBy.isEmpty && q.distinct.isNone

/-- The existing evaluator builds records that no row order changes. Each subquery passes
{name}`Query.ignoresRowOrder`, which tests how the block builds its records before the
window. A window can still change which rows reach the parent. For a derived run whose
rows are uncertain ({name}`SubqueryRun.sourceCertain` is false), {name}`QuerySource.join`
gives no source rows, so the parent has no present run.
The root passes {name}`Query.ignoresRowOrder`, or it is listable on the present source
rows ({name}`Query.listableOn`).
For example, {lit}`SELECT count(*) FROM t a JOIN (SELECT id FROM t) b ON a.id = b.id` passes
and {lit}`SELECT group_concat(id) FROM (SELECT id FROM t)` fails. -/
def Query.orderFixed (q : Query) (subs : List Query) (ctx : EvalContext)
    (present : Option (SourceRows × QueryRun)) : Bool :=
  subs.all Query.ignoresRowOrder &&
    (q.ignoresRowOrder || present.any fun (source, _) => q.listableOn ctx source.rows)

/-- The answer of the structural link, when the link gives one. A query that
{name}`Query.usesBlock` accepts, a query with an expression subquery and a query whose
readiness the link leaves open give no answer. A present modeled answer has priority over a
definite linked answer only when the statement passes {name}`Query.orderFixed`.
Use no initial database for a single-state query. -/
def Query.linkedAnswer (q : Query) (subs : List Query) (ctx : EvalContext) (db : Database)
    (initial : Option Database) (present : Option (SourceRows × QueryRun)) : Option NestedAnswer :=
      do
  guard (!(q.usesBlock subs))
  let root ← q.link? subs
  let ending ← root.readiness ctx db initial
  if ending == .may then return .refused
  guard (!(present.isSome && q.readyWith subs ctx present && q.orderFixed subs ctx present))
  guard (root.tree.admits ctx db initial none false)
  match ending with
  | .done =>
    let sample ← root.run ctx db initial root.tree.sample
    return .rows sample ((root.onlyRanking ctx db initial).map fun r => [r.canon])
  | .mismatch => return .mismatch
  | .overflow _ => return .overflow
  | .function => return .function
  | .may => return .refused

/-- Classify a structurally linked SELECT for dispatch. A missing answer uses the existing
evaluator. That evaluator reads each nested result as one list, so it gives one certain value
for an aggregate over rows whose order SQLite does not promise. When
{name}`Query.linkedAnswer` gives no answer, the existing evaluator therefore answers only a
statement that {name}`Query.usesBlock` accepts, one that passes {name}`Query.orderFixed`,
or one whose link has a single ranking ({name}`LinkedRoot.onlyRanking`).
Every other statement is refused. For example, a parent sum over a derived concatenation can still
lack an answer when the child gives different bags.
Use no initial database for a single-state query. -/
def Query.structuralAnswer (q : Query) (subs : List Query) (ctx : EvalContext) (db : Database)
    (initial : Option Database) (present : Option (SourceRows × QueryRun)) : Option NestedAnswer :=
  match q.linkedAnswer subs ctx db initial present with
  | some answer => some answer
  | none =>
    if q.usesBlock subs || q.orderFixed subs ctx present ||
        (q.link? subs).any (fun root => (root.onlyRanking ctx db initial).isSome) then none
    else some .refused

/-- Decide the expression case after the raw statement run. An old exact result or error needs
fixed result records and fixed reads. An exhaustive listing can admit an aggregate reader
even when its scalar head varies across input orders. A sample needs successful total reads,
a successful ending, a ranking and admitted observations. It carries the exact alternatives when
{name}`ExpressionRoot.listings` succeeds within {name}`expressionListingBudget`. -/
def ExpressionRoot.answer {q : Query} (p : ExpressionRoot q) (base : EvalContext) (db : Database)
    (initial : Option Database) (present : Option (SourceRows × QueryRun)) : Option NestedAnswer :=
  let old := present.isSome && q.readyWith p.subs base present
  let ctx := p.withTable base db initial [] p.subs.length
  let src := q.source base db initial
  let ls := p.levels base db initial [] p.subs.length
  let checked := fun sample => p.tree.checkReads db initial
    (p.checkBodies base db initial sample
      (old || sample && (p.listings base db initial expressionListingBudget).isSome) p.subs.length) ctx ls.tail none
  let fixed := src.any fun s =>
    q.listableOn ctx s.rows &&
      (p.expansion.children == .nil || (p.tree.onlyRankings ctx db initial none).isSome) &&
      checked false
  let refused := if old then some NestedAnswer.refused else none
  if (q.plainScans p.subs && base.aggregates.isEmpty) ||
      old && fixed then none else
  if p.totalReads base db initial && p.readiness base db initial == some .done &&
      p.tree.admits ctx db initial none false &&
      checked true then
    match p.run base db initial p.sample with
    | some r =>
      if r.hasRanking then some (.rows r (p.listings base db initial expressionListingBudget))
      else refused
    | none => refused
  else refused

/-- Classify a statement for its public result. Use the existing block and structural choices
when no expression body or inherited aggregate value is present. For a linked reader, use
{name}`ExpressionRoot.answer` on the same pair of databases as the raw statement run. -/
def Query.nestedAnswer (q : Query) (subs : List Query) (ctx : EvalContext) (db : Database)
    (initial : Option Database) (present : Option (SourceRows × QueryRun)) : Option NestedAnswer :=
  match q.readerRoot? subs ctx with
  | some p => p.answer ctx db initial present
  | none => q.structuralAnswer subs ctx db initial present

/-- Whether dispatch has a modeled statement run. An absent linked answer uses
the block readiness test. Use no initial database for a single-state observation. -/
def Query.described (q : Query) (clock : Int) (counts : Counters) (params : List Value)
    (db : Database) (subs : List Query) (initial : Option Database := none) : Bool :=
  let ctx := statementContext clock counts params db subs initial
  let ran := q.runOn clock counts params db subs initial
  match q.nestedAnswer subs ctx db initial ran with
  | some .refused => false
  | some .overflow | some .mismatch | some .function | some (.rows ..) => true
  | none => q.readyWith subs ctx ran

end Resolved

/-! The results that SQLite may give for a query (ADR 0018, D6, ADR 0034). SQLite promises the
order of {lit}`ORDER BY` only: rows that its terms do not separate, and every row of a query without
{lit}`ORDER BY`, may come in any order. So the model gives each result as ranked rows, each tie
group a bag of rows, and gives every result that a window cuts out of the groups: a group that
{lit}`LIMIT` or {lit}`OFFSET` cuts may give any of its rows that the window takes.
{lit}`PossibleResultsLaws.lean` relates the list to the one result of {lit}`Query.results`. -/

/-- The listed rankings of a SELECT statement. A linked answer with a list supplies
its canonical rankings. Other linked answers give no list. For a block
with source rows and a bound window, use {name}`Resolved.Query.possibleResults`.
For example, a single literal row has one ranking. Omit the initial database outside a
two-state observation. -/
def Resolved.Query.possibleOn (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query)
    (initial : Option Database := none) : Option (List (Bags.Ranked (List Value))) :=
  let context := Resolved.statementContext clock counters parameters database subqueries initial
  let ran := query.runOn clock counters parameters database subqueries initial
  match query.nestedAnswer subqueries context database initial ran with
  | some (.rows _ (some rankings)) => some rankings
  | some .refused | some .overflow | some .mismatch | some .function
  | some (.rows _ none) => none
  | none => (query.source context database initial).bind fun source =>
      (query.bindWindow parameters).map fun bound => bound.possibleResults context source.rows

end Belay.Sqlite.Model
