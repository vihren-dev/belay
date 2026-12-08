import SelectExtremumCases

set_option doc.verso true
set_option sql.check false
set_option maxRecDepth 8192

/-! Acceptance case A09, the empty and NULL cases (ADR 0027), through the all-NULL rule
({lit}`Aggregate.eval_allNull`): over every database with the catalog of {lit}`orders` and no stored
row, {lit}`min`, {lit}`max`, {lit}`sum`, {lit}`avg` and {lit}`group_concat` are NULL and
{lit}`total` is 0.0, in one row; over every database with the catalog of {lit}`nullable` whose
customers are all NULL, the same holds for {lit}`customer`, and {lit}`count(customer)` is 0 where
{lit}`count(*)` counts the rows. -/

namespace SelectNullAggregateCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open SelectGroupCases SelectCountCases SelectExtremumCases

/-- The A09 query of every aggregate of the amounts and the joined customers. -/
def emptyAggregates : Script :=
  sql r"SELECT min(amount), max(amount), sum(amount), avg(amount), total(amount), group_concat(customer) FROM orders"

/-- The query of the aggregates of the amounts has one statement. -/
theorem emptyAggregates_one : emptyAggregates.statements.length = 1 := rfl

/-- The query to which {name}`emptyAggregates` resolves; its last {lit}`max` call decides the row of
the group. -/
def emptyQuery : Resolved.Query :=
  { ungroupedQuery [.aggregate (.min (.column 2) .binary), .aggregate (.max (.column 2) .binary), .aggregate (.sum (.column 2)),
      .aggregate (.avg (.column 2)), .aggregate (.total (.column 2)), .aggregate (.groupConcat (.column 1) none)]
      ["min(amount)", "max(amount)", "sum(amount)", "avg(amount)", "total(amount)", "group_concat(customer)"] with
    deciding := some (.max (.column 2) .binary) }
/-- A09, empty input: for every database with the catalog of {name}`orders` and no stored row, and
every environment, the program {name}`query` of {name}`emptyAggregates`, run at the initial
context, ends with one row: NULL for {lit}`min`, {lit}`max`, {lit}`sum` and {lit}`avg`, the REAL
0.0 for {lit}`total`, and NULL for {lit}`group_concat`. Proof sketch: as {name}`min_amount`; over
no row each choice of a call reads no row ({name}`columnCall_eval_of_nulls`), and
{name}`Resolved.Aggregate.eval_allNull` gives each value. -/
theorem empty_aggregates (db : Database) (env : Env) (schema : db.HasCatalog orders)
    (empty : ordersRows db = []) :
    (query emptyAggregates emptyAggregates_one).check (fun result _ =>
      result = .ok [[.null, .null, .null, .null, realValue (Float.ofInt 0), .null]])
      (ExecutionContext.initial db env) := by
  refine Sql.check_query_ready_catalog (selected := emptyQuery) (position := 0)
    (shape := ordersShape) rfl rfl rfl schema rfl rfl (by decide +kernel)
    (by unfold Resolved.Statement.Calm; decide) rfl rfl rfl
    (by rw [orders_scan db schema, empty]; decide +kernel)
    fun _ meaning list arranged _ _ => ?_
  rw [orders_scan db schema] at meaning
  obtain ⟨choice, valid, rfl⟩ :=
    Resolved.Query.arrange_meaningOn_ungrouped rfl rfl rfl rfl rfl rfl rfl meaning arranged
  rw [Resolved.filtered_of_filter_none _ rfl, empty] at valid ⊢
  have read : ∀ (index : Nat) (call : Resolved.Aggregate),
      emptyQuery.columns[index]? = some (.aggregate call) →
      call.eval (Resolved.EvalContext.bound []) [] (choice.columnCall index) =
        call.eval (Resolved.EvalContext.bound []) [] {} := fun index call column => by
    obtain ⟨order, perm, value⟩ := columnCall_eval_of_nulls valid column nofun
    rw [value, List.perm_nil.mp perm]
  obtain ⟨-, sum, -, avg, total, min, max, -⟩ :=
    Resolved.Aggregate.eval_allNull (Resolved.EvalContext.bound []) [] (.column 2) .binary nofun
  obtain ⟨-, -, -, -, -, -, -, concat⟩ :=
    Resolved.Aggregate.eval_allNull (Resolved.EvalContext.bound []) [] (.column 1) .binary nofun
  simp [Resolved.Query.groupRecord, emptyQuery, ungroupedQuery, read 0 _ rfl, read 1 _ rfl,
    read 2 _ rfl, read 3 _ rfl, read 4 _ rfl, read 5 _ rfl, sum, avg, total, min, max, concat]

/-- The catalog table of {name}`nullable`. -/
def nullableShape : CatalogTable :=
  ((nullable.raw.catalog.findTable (name! "orders")).get (by decide +kernel)).2

/-- The scan of the table {lit}`orders` of a database with the catalog of {name}`nullable`. -/
abbrev nullableRows (db : Database) : List (List Value) :=
  Resolved.sourceRows { shape := nullableShape, rows := db.raw.rows.getD 0 [] }

/-- For every database with the catalog of {name}`nullable`, the scan of the table at position 0
({name}`Database.scanAt`) is {name}`nullableRows`. Proof sketch:
{name}`Database.table_of_catalog`. -/
theorem nullable_scan (db : Database) (schema : db.HasCatalog nullable) :
    db.scanAt 0 = nullableRows db :=
  (Database.table_of_catalog schema (shape := nullableShape) (by decide +kernel)).2

/-- The A09 query of every aggregate of the customers, and the number of rows. -/
def nullCustomers : Script :=
  sql r"SELECT min(customer), max(customer), sum(customer), group_concat(customer), count(customer), count(*) FROM orders"

/-- The query of the aggregates of the customers has one statement. -/
theorem nullCustomers_one : nullCustomers.statements.length = 1 := rfl

/-- The query to which {name}`nullCustomers` resolves; its last {lit}`max` call decides the row of
the group. -/
def nullQuery : Resolved.Query :=
  { ungroupedQuery [.aggregate (.min (.column 1) .binary), .aggregate (.max (.column 1) .binary),
      .aggregate (.sum (.column 1)), .aggregate (.groupConcat (.column 1) none),
      .aggregate (.count (.column 1)), .aggregate .countRows]
      ["min(customer)", "max(customer)", "sum(customer)", "group_concat(customer)",
        "count(customer)", "count(*)"] with
    deciding := some (.max (.column 1) .binary) }

/-- For every list of NULL values, the exact overflow test of {lit}`SUM` ({name}`sumOrderTest`)
gives {name}`RangeExit.never`: no arrangement of the values overflows. Proof sketch: each NULL
value is of the integer class with the weight 0, so each sum of the weights is 0. -/
theorem sumOrderTest_of_nulls {values : List Value}
    (nulls : ∀ value ∈ values, value.isNull = true) : sumOrderTest values = some .never := by
  rw [List.eq_replicate_iff.mpr ⟨rfl, fun value member => Resolved.Value.eq_null_of_isNull
    (nulls value member)⟩]
  generalize values.length = count
  simp [sumOrderTest, rangeExit, positivePart, negativePart, Value.sumIntegerClass,
    Value.sumWeight, Value.sumInput?, fitsInt64Range, int64Minimum,
    int64Maximum]

/-- A09, NULL input: for every database with the catalog of {name}`nullable` whose customer is NULL
on every row of the scan, and every environment, the program {name}`query` of
{name}`nullCustomers`, run at the initial context, ends with one row: NULL for {lit}`min`,
{lit}`max`, {lit}`sum` and {lit}`group_concat`, 0 for {lit}`count(customer)`, and the number of
rows for {lit}`count(*)`. Proof sketch: as {name}`empty_aggregates`; the choice of each call reads
a permutation of the rows ({name}`columnCall_eval_of_nulls`), on which each customer is also NULL;
{name}`sumOrderTest_of_nulls` gives that {lit}`sum` does not overflow. -/
theorem null_customers (db : Database) (env : Env) (schema : db.HasCatalog nullable)
    (nulls : ∀ row ∈ nullableRows db, (cell 1 row).isNull = true) :
    (query nullCustomers nullCustomers_one).check (fun result _ =>
      result = .ok [[.null, .null, .null, .null, .integer 0, .integer (nullableRows db).length]])
      (ExecutionContext.initial db env) := by
  have noOverflow : nullQuery.overflowOutcome (Resolved.EvalContext.bound []) (db.scanAt 0) =
      some false := by
    rw [nullable_scan db schema, Resolved.Query.overflowOutcome,
      Resolved.filtered_of_filter_none _ (query := nullQuery) rfl,
      Resolved.queryGroups_ungrouped _ (query := nullQuery) rfl]
    have never := sumOrderTest_of_nulls (values := (nullableRows db).map (cell 1))
      (by simpa using nulls)
    simp [nullQuery, ungroupedQuery, Resolved.Query.overflowExits, Resolved.Aggregate.overflowExit,
      never]
  refine Sql.check_query_ready_catalog (selected := nullQuery) (position := 0)
    (shape := nullableShape) rfl rfl rfl schema rfl rfl (by decide +kernel)
    (by unfold Resolved.Statement.Calm; decide) rfl rfl rfl noOverflow
    fun _ meaning list arranged _ _ => ?_
  rw [nullable_scan db schema] at meaning
  obtain ⟨choice, valid, rfl⟩ :=
    Resolved.Query.arrange_meaningOn_ungrouped rfl rfl rfl rfl rfl rfl rfl meaning arranged
  rw [Resolved.filtered_of_filter_none _ rfl] at valid ⊢
  generalize nullableRows db = rows at nulls valid ⊢
  have read : ∀ (index : Nat) (call : Resolved.Aggregate),
      nullQuery.columns[index]? = some (.aggregate call) →
      (∀ operand collation, (call = .min operand collation ∨ call = .max operand collation) →
        operand = .column 1) →
      ∃ order : List (List Value), order.length = rows.length ∧
        (∀ row ∈ order, (cell 1 row).isNull = true) ∧
        call.eval (Resolved.EvalContext.bound []) rows (choice.columnCall index) =
          call.eval (Resolved.EvalContext.bound []) order {} := fun index call column operand => by
    obtain ⟨order, perm, value⟩ := columnCall_eval_of_nulls valid column
      fun _ _ which => (operand _ _ which) ▸ nulls
    exact ⟨order, perm.length_eq, fun row member => nulls row (perm.mem_iff.mp member), value⟩
  have extremum : ∀ operand collation, ∀ call : Resolved.Aggregate,
      call = .min (.column 1) .binary ∨ call = .max (.column 1) .binary →
      (call = .min operand collation ∨
        call = .max operand collation) → operand = .column 1 := by
    rintro _ _ _ (rfl | rfl) (h | h) <;> cases h <;> rfl
  have other : ∀ call : Resolved.Aggregate, (∀ operand collation, call ≠ .min operand collation ∧
      call ≠ .max operand collation) → ∀ operand collation, (call = .min operand collation ∨
        call = .max operand collation) → operand = .column 1 :=
    fun _ never operand collation which => absurd which (by simp [never operand collation])
  obtain ⟨o0, -, n0, e0⟩ := read 0 _ rfl (extremum · · _ (.inl rfl))
  obtain ⟨o1, -, n1, e1⟩ := read 1 _ rfl (extremum · · _ (.inr rfl))
  obtain ⟨o2, -, n2, e2⟩ := read 2 _ rfl (other _ (by simp))
  obtain ⟨o3, -, n3, e3⟩ := read 3 _ rfl (other _ (by simp))
  obtain ⟨o4, -, n4, e4⟩ := read 4 _ rfl (other _ (by simp))
  obtain ⟨o5, l5, -, e5⟩ := read 5 _ rfl (other _ (by simp))
  have min := (Resolved.Aggregate.eval_allNull _ o0 (.column 1) .binary n0).2.2.2.2.2.1
  have max := (Resolved.Aggregate.eval_allNull _ o1 (.column 1) .binary n1).2.2.2.2.2.2.1
  have sum := (Resolved.Aggregate.eval_allNull _ o2 (.column 1) .binary n2).2.1
  have concat := (Resolved.Aggregate.eval_allNull _ o3 (.column 1) .binary n3).2.2.2.2.2.2.2
  have count := (Resolved.Aggregate.eval_allNull _ o4 (.column 1) .binary n4).1
  simp [Resolved.Query.groupRecord, nullQuery, ungroupedQuery, e0, e1, e2, e3, e4, e5, min, max,
    sum, concat, count, Resolved.countRows_eval, l5]

/-- A09 instances: {name}`orders` has no row, and the one customer of {name}`nullable` is NULL. -/
example : (query emptyAggregates emptyAggregates_one).check (fun result _ =>
      result = .ok [[.null, .null, .null, .null, realValue (Float.ofInt 0), .null]])
      (ExecutionContext.initial orders Env.default) ∧
    (query nullCustomers nullCustomers_one).check (fun result _ =>
      result = .ok [[.null, .null, .null, .null, .integer 0, .integer 1]])
      (ExecutionContext.initial nullable Env.default) :=
  ⟨empty_aggregates orders Env.default rfl (by decide +kernel),
    null_customers nullable Env.default rfl (by decide +kernel)⟩

#print axioms empty_aggregates
#print axioms nullable_scan
#print axioms sumOrderTest_of_nulls
#print axioms null_customers

end SelectNullAggregateCases
