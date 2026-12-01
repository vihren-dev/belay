import Belay
import SelectCallChoices

set_option doc.verso true
set_option sql.check false

/-! Acceptance case A09 for {lit}`sum` (ADR 0027): {lit}`SELECT sum(cents) FROM ledger` over every
database whose catalog has a table {lit}`ledger` with a column {lit}`cents`. SQLite does not fix
the order in which {lit}`sum` reads the rows, and an integer sum fails with
{lit}`integer overflow` when a running sum leaves the 64-bit range. So the claims read the test
of the overflow over each order ({name}`Belay.Sqlite.Model.sumOrderTest`): when each order
overflows, the run fails; when no order overflows, the run ends with one row, the sum over some
order of the rows, also the row of NULL for a table without a row. When only some orders
overflow, the model gives no output ({name}`Belay.Sqlite.Model.Output.unmodeled`), and no claim
follows. Each claim has instances on databases, where {lit}`decide +kernel` checks its premise,
so that no claim is vacuous. -/

namespace SelectSumCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database

/-- The A09 query: the sum of the cents of the ledger. -/
def sumCents : Script := sql r"SELECT sum(cents) FROM ledger"

/-- The A09 query has one statement. -/
theorem sumCents_one : sumCents.statements.length = 1 := rfl

/-- The scan of the table at {lit}`position` with the catalog table {lit}`table`. -/
abbrev scanOf (db : Database) (position : Nat) (table : CatalogTable) : List (List Value) :=
  Resolved.sourceRows { shape := table, rows := db.raw.rows.getD position [] }

/-- The sum of the column at {lit}`index`, as the query resolves it. -/
abbrev centsSum (index : Nat) : Resolved.Aggregate := .sum (.column index)

/-- The values of the column at {lit}`index` on the rows, in the order of the rows. -/
abbrev centsOf (rows : List (List Value)) (index : Nat) : List Value :=
  rows.map ((Resolved.Expr.column index).eval (Resolved.EvalContext.bound []))

/-- The query to which {name}`sumCents` resolves: the whole-table aggregate of the column. -/
abbrev sumQuery (position index : Nat) : Resolved.Query :=
  Resolved.Query.aggregateOf [.first position] none (centsSum index) "sum(cents)"

/-- For every database whose catalog has a table {lit}`ledger` at {lit}`position` with a column
{lit}`cents` at {lit}`index`, and all counters, the statement of {name}`sumCents` resolves to
{name}`sumQuery` and leaves the state as it is. Proof sketch:
{name}`resolveStatement_select_aggregate` with the column of the table
({name}`resolveOperand_identifier_table`) and no condition. -/
theorem sumCents_resolved (db : Database) (counters : Counters) {position index : Nat}
    {table : CatalogTable}
    (found : db.raw.catalog.findTable (name! "ledger") = some (position, table))
    (column : columnPosition table.columns (name! "cents") = some index) :
    resolveStatement runContext (db.raw.connection counters).resolveState
      (match sumCents.statements with | (statement, _) :: _ => statement | [] => .begin) =
      .ok (.query (sumQuery position index) [], (db.raw.connection counters).resolveState) :=
  resolveStatement_select_aggregate runContext (db.raw.connection counters).resolveState
    { table := name! "ledger", alias := none } none "sum" (.identifier (name! "cents") .none) none
    "sum(cents)" .sum rfl position table (.column index) _ none rfl rfl rfl found
    (resolveOperand_identifier_table column) rfl (.inl ⟨rfl, rfl⟩)

/-- For every position and index, the statement of {name}`sumQuery` is calm: its one expression is
a column. Proof sketch: {name}`Resolved.Statement.Calm.aggregateOf_first`. -/
theorem sumQuery_calm (position index : Nat) :
    (Resolved.Statement.query (sumQuery position index) []).Calm :=
  Resolved.Statement.Calm.aggregateOf_first position none _ _ (by simp)
    (by simp [Resolved.Output.operands, Resolved.Expr.calm_column])

/-- For every position, index, list of rows and case {lit}`outcome` that the overflow test gives
for the values of the column on the rows ({name}`sumOrderTest`): the overflow of
{name}`sumQuery` over the rows in each arrangement ({lit}`Resolved.Query.overflowOutcome`) is
{lean}`some false` for {name}`RangeExit.never`, {lean}`some true` for {name}`RangeExit.always`, and
{lean}`none` for {name}`RangeExit.sometimes`. Proof sketch: the query has one group, all the rows,
and its one call is the sum of the column. -/
theorem sumQuery_overflowOutcome (position index : Nat) (rows : List (List Value))
    {outcome : RangeExit} (test : sumOrderTest (centsOf rows index) = some outcome) :
    (sumQuery position index).overflowOutcome (Resolved.EvalContext.bound []) rows =
      match outcome with
      | .never => some false
      | .sometimes => none
      | .always => some true := by
  have all : Resolved.filtered (Resolved.EvalContext.bound []) (sumQuery position index) rows =
      rows := Resolved.filtered_of_filter_none _ (query := sumQuery position index) rfl rows
  simp only [centsOf] at test
  unfold Resolved.Query.overflowOutcome
  rw [all]
  cases outcome <;>
    simp [Resolved.Query.aggregateOf, test, Resolved.Query.overflowExits,
      Resolved.Aggregate.overflowExit, Resolved.queryGroups]

/-- For every database whose catalog has a table {lit}`ledger` at {lit}`position` with a column
{lit}`cents` at {lit}`index`, every environment, property {lit}`property` and property
{lit}`code` of a result code: when each order of the cents of the scan overflows
({name}`RangeExit.always`), the run of {name}`sumCents` returns no result, and it returns an error
with the property {lit}`code` exactly when {lit}`code` holds of the code of
{name}`ExecutionError.integerOverflow`. Proof sketch: the resolution
({name}`sumCents_resolved`), {name}`sumQuery_overflowOutcome` and the overflow rule
{name}`Run.query_overflow_calmTable`. -/
theorem sumCents_overflow (db : Database) (env : Env) {position index : Nat} {table : CatalogTable}
    (found : db.raw.catalog.findTable (name! "ledger") = some (position, table))
    (column : columnPosition table.columns (name! "cents") = some index)
    (always : sumOrderTest (centsOf (scanOf db position table) index) = some .always)
    (property : Bags.Ranked (List Value) → Prop) (code : Nat → Prop) :
    ¬ (db.run (query sumCents sumCents_one) env).returnsResult property ∧
      ((db.run (query sumCents sumCents_one) env).returnsError code ↔
        code ExecutionError.integerOverflow.primaryCode) :=
  Run.query_overflow_calmTable (script := sumCents) rfl sumCents_one db env
    (runScriptStep_output_of_resolved (sumCents_resolved db env.counters found column)) rfl
    (Database.table_of_findTable _ _ _ _ found) (sumQuery_calm position index) rfl rfl rfl
    (sumQuery_overflowOutcome position index _ always) property code

/-- For every database and environment as in {name}`sumCents_overflow`: when no order of the cents
of the scan overflows ({name}`RangeExit.never`), the program {name}`query` of {name}`sumCents`,
run at the initial context, ends with one row: the sum of the column over some permutation of the
scanned rows, with the default choice of the call. The order matters only for REAL values, whose
sum rounds. Proof sketch: the ready catalog rule ({name}`Sql.check_query_ready_catalog`) with the
database as its own catalog; the meaning of the ungrouped query gives one row
({name}`Resolved.Query.arrange_meaningOn_ungrouped`), and the choice of the call reads a
permutation of the rows ({name}`SelectGroupCases.columnCall_eval_of_nulls`). -/
theorem sumCents_check (db : Database) (env : Env) {position index : Nat} {table : CatalogTable}
    (found : db.raw.catalog.findTable (name! "ledger") = some (position, table))
    (column : columnPosition table.columns (name! "cents") = some index)
    (never : sumOrderTest (centsOf (scanOf db position table) index) = some .never) :
    (query sumCents sumCents_one).check (fun result _ => ∃ arranged : List (List Value),
        arranged.Perm (scanOf db position table) ∧
        result = .ok [[(centsSum index).eval (Resolved.EvalContext.bound []) arranged]])
      (ExecutionContext.initial db env) := by
  have present := Catalog.tableAt_of_findTable found
  have scan := (Database.table_of_catalog (db := db) (catalog := db) rfl present).2
  refine Sql.check_query_ready_catalog (selected := sumQuery position index)
    (position := position) (shape := table) (catalog := db) rfl rfl rfl rfl
    (sumCents_resolved db {} found column) rfl present (sumQuery_calm position index) rfl rfl rfl
    (by rw [scan]; exact sumQuery_overflowOutcome position index _ never)
    fun _ meaning list arranged _ _ => ?_
  rw [scan] at meaning
  obtain ⟨choice, valid, rfl⟩ :=
    Resolved.Query.arrange_meaningOn_ungrouped rfl rfl rfl rfl rfl rfl rfl meaning arranged
  rw [Resolved.filtered_of_filter_none _ rfl] at valid ⊢
  obtain ⟨order, perm, value⟩ :=
    SelectGroupCases.columnCall_eval_of_nulls valid (index := 0) rfl (by simp)
  exact ⟨order, perm, by simpa [Resolved.Query.groupRecord, Resolved.Query.aggregateOf] using value⟩

/-- A09 for {lit}`sum`, the claims of an overflow: for every database as in
{name}`sumCents_overflow` such that each order of the cents of the scan overflows,
{lit}`Fails` of {name}`sumCents` holds, and {lit}`Holds` and {lit}`Empty` of it do not hold.
Proof sketch: {name}`sumCents_overflow` in the default environment through
{name}`Run.send_returnsResult_iff_query` and {name}`Run.send_returnsError_iff_query`. -/
theorem sumCents_fails (db : Database) {position index : Nat} {table : CatalogTable}
    (found : db.raw.catalog.findTable (name! "ledger") = some (position, table))
    (column : columnPosition table.columns (name! "cents") = some index)
    (always : sumOrderTest (centsOf (scanOf db position table) index) = some .always) :
    Fails sumCents db ∧ ¬ Holds sumCents db ∧ ¬ Belay.Sqlite.Empty sumCents db := by
  have error := sumCents_overflow db Env.default found column always
  refine ⟨(Run.send_returnsError_iff_query sumCents_one db _ _).mpr
    ((error (fun _ => True) _).2.mpr trivial), fun holds => ?_, fun empty => ?_⟩
  · exact (error _ (fun _ => True)).1
      ((Run.send_returnsResult_iff_query sumCents_one db _ _).mp holds)
  · exact (error _ (fun _ => True)).1
      ((Run.send_returnsResult_iff_query sumCents_one db _ _).mp empty)

#print axioms sumCents_resolved
#print axioms sumQuery_overflowOutcome
#print axioms sumCents_overflow
#print axioms sumCents_check
#print axioms sumCents_fails

end SelectSumCases
