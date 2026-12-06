import Belay.Sqlite.Model.Programs.Scripts.ReadinessExamples

set_option doc.verso true

/-! Kernel examples of {lit}`SELECT DISTINCT` under {lit}`NOCASE` in a run (ADR 0035, D4, D5 and
D11). A table {lit}`orders(customer TEXT COLLATE NOCASE)` gets the rows {lit}`'acme'` and
{lit}`'ACME'`, which are one class under {lit}`NOCASE`. SQLite keeps one of them, and which one
depends on its plan:

* the query {lit}`SELECT DISTINCT customer FROM orders` gives {lit}`Output.permitted` with the
  sample {lit}`'acme'`, and the run permits the other result {lit}`'ACME'`;
* the query {lit}`SELECT customer, count(*) FROM orders GROUP BY customer` gives
  {lit}`Output.permitted` too;
* the readers that the meaning does not cover yet keep their refusal: {lit}`INSERT … SELECT
  DISTINCT`, a derived source {lit}`FROM (SELECT DISTINCT …)` (the same test as each subquery),
  a query statement with a {lit}`DISTINCT` over a derived source, and a trigger program with a
  {lit}`SELECT DISTINCT` step end the run with {lit}`Output.unmodeled`;
* without {lit}`COLLATE NOCASE` the two rows are two classes, and each reader runs. -/

namespace Belay.Sqlite.Model.DistinctReaderExamples

open Belay.Sqlite.Model Syntax Resolution.Examples ScriptRunExamples ReadinessExamples

/-- The result column {lit}`customer`. -/
def customerColumn : ResultColumn := .expression (.identifier (name! "customer") .none) none ""

/-- The table reference {lit}`orders`. -/
def ordersReference : TableReference := { table := name! "orders", alias := none }

/-- {lit}`CREATE TABLE orders(customer TEXT)`, with {lit}`COLLATE NOCASE` on the column when
{lit}`collated` is {lean}`true`. -/
def createOrders (collated : Bool) : Syntax.Statement :=
  .createTable (name! "orders")
    [{ column (name! "customer") with
      constraints := if collated then [.collate (name! "nocase")] else [] }] []

/-- The rows {lit}`'acme'` and {lit}`'ACME'`. -/
def insertOrders : Syntax.Statement :=
  .insert (name! "orders") none [[textLiteral "acme"], [textLiteral "ACME"]] []

/-- The table and its rows, with or without {lit}`COLLATE NOCASE`. -/
def ordersScript (collated : Bool) : List Syntax.Statement := [createOrders collated, insertOrders]

/-- {lit}`SELECT DISTINCT customer FROM orders`. -/
def distinctCustomers : Syntax.Statement :=
  .select [customerColumn] (some ordersReference) [] none [] [] none none [] none true

/-- The body {lit}`SELECT DISTINCT customer FROM orders` of an {lit}`INSERT … SELECT`. -/
def distinctBody : SelectBody :=
  { columns := [customerColumn], source := some ordersReference, joins := [], filter := none,
    groupBy := [], orderBy := [], limit := none, offset := none, distinct := true }

/-- {lit}`CREATE TABLE copy(customer TEXT)`. -/
def createCopy : Syntax.Statement := .createTable (name! "copy") [column (name! "customer")] []

/-- {lit}`INSERT INTO copy SELECT DISTINCT customer FROM orders`. -/
def insertDistinct : Syntax.Statement := .insertSelect (name! "copy") none distinctBody []

/-- {lit}`SELECT customer FROM (SELECT DISTINCT customer FROM orders) AS d`. -/
def derivedDistinct : Syntax.Statement :=
  .select [customerColumn] (some { table := name! "", alias := some (name! "d"), query := some 0 })
    [] none [] [] none none
    [{ columns := [customerColumn], source := some ordersReference, joins := [], filter := none,
       groupBy := [], orderBy := [], limit := none, offset := none, parent := none,
       distinct := true }]

/-- {lit}`SELECT DISTINCT customer FROM (SELECT customer FROM orders) AS d`: the derived source
has no {lit}`DISTINCT`, and the query statement has one. -/
def distinctOverDerived : Syntax.Statement :=
  .select [customerColumn] (some { table := name! "", alias := some (name! "d"), query := some 0 })
    [] none [] [] none none
    [{ columns := [customerColumn], source := some ordersReference, joins := [], filter := none,
       groupBy := [], orderBy := [], limit := none, offset := none, parent := none,
       distinct := false }] none true

/-- {lit}`SELECT customer, count(*) FROM orders GROUP BY customer`. -/
def groupCustomers : Syntax.Statement :=
  .select [customerColumn, .expression (.callStar "count") none ""] (some ordersReference) [] none
    [.identifier (name! "customer") .none] [] none none

/-- {lit}`CREATE TABLE log(x)` and a trigger {lit}`AFTER INSERT ON log` whose program is
{lit}`SELECT DISTINCT customer FROM orders`, then an INSERT into {lit}`log`. -/
def triggerScript : List Syntax.Statement :=
  [.createTable (name! "log") [column (name! "x") none] [],
    .createTrigger (name! "r") false .after .insert (name! "log") none
      [.select [customerColumn] (some ordersReference) [] none [] [] none none [] none true],
    .insert (name! "log") none [[.numeric "1"]] []]

/-- The owner's example: the query gives {lit}`Output.permitted` with the sample {lit}`'acme'`. -/
example : (outputs (ordersScript true ++ [distinctCustomers]) ==
    [.done 0, .done 2, .permitted [Bags.Bag.ofList [[textValue "acme"]]]]) = true := by
  decide +kernel

/-- {lit}`GROUP BY customer` under {lit}`NOCASE` makes one group of the two rows, and the
result column reads either row: the query gives {name}`Output.permitted` with the sample
{lit}`'acme'` and the count 2. -/
example : (outputs (ordersScript true ++ [groupCustomers]) ==
    [.done 0, .done 2, .permitted [Bags.Bag.ofList [[textValue "acme", .integer 2]]]]) = true := by
  decide +kernel

/-- {lit}`INSERT … SELECT DISTINCT` keeps its refusal: the run ends with
{lit}`Output.unmodeled`. -/
example : (outputs (ordersScript true ++ [createCopy, insertDistinct]) ==
    [.done 0, .done 2, .done 0, .unmodeled unmodeledHere]) = true := by
  decide +kernel

/-- A derived source keeps the refusal of each subquery: the query gives no result. -/
example : (outputs (ordersScript true ++ [derivedDistinct]) ==
    [.done 0, .done 2, .unmodeled "the model gives no result for this query"]) = true := by
  decide +kernel

/-- A query statement with a derived source is outside the meaning, so it keeps the refusal of
its own uncertain {lit}`DISTINCT` ({name}`Resolved.Query.readyWith`): the run ends with
{lit}`Output.unmodeled`. -/
example : (outputs (ordersScript true ++ [distinctOverDerived]) ==
    [.done 0, .done 2, .unmodeled unmodeledHere]) = true := by
  decide +kernel

/-- A trigger program keeps its refusal: the INSERT that fires it ends the run. -/
example : (outputs (ordersScript true ++ triggerScript) ==
    [.done 0, .done 2, .done 0, .done 0, .unmodeled unmodeledHere]) = true := by
  decide +kernel

/-- Without {lit}`COLLATE NOCASE` each reader runs: the copy gets two rows, the derived source
gives both rows, and the trigger runs. -/
example : (outputs (ordersScript false ++ [createCopy, insertDistinct, derivedDistinct] ++
    triggerScript) ==
    [.done 0, .done 2, .done 0, .done 2,
      Output.bag [[textValue "acme"], [textValue "ACME"]], .done 0, .done 0, .done 1]) = true := by
  decide +kernel

/-- The connection after {name}`ordersScript` with {lit}`COLLATE NOCASE`. -/
def ordersConnection : Connection :=
  (runScriptFrom runContext none 0 { state := { database := {} } }
    (bindValues (ordersScript true) [])).connection

/-- The resolution of {name}`distinctCustomers` on {name}`ordersConnection`. -/
def distinctResolution : Except NodeRestriction (Resolved.Statement × ResolveState) :=
  resolveStatement runContext ordersConnection.resolveState distinctCustomers

/-- The query of {name}`distinctResolution`, or {name}`concatQuery` when it gives no query. -/
def distinctQuery : Resolved.Query :=
  match distinctResolution with
  | .ok (.query query _, _) => query
  | _ => concatQuery

/-- The state after {name}`distinctResolution`, or the state before it on an error. -/
def distinctAfter : ResolveState :=
  match distinctResolution with
  | .ok (_, after) => after
  | .error _ => ordersConnection.resolveState

/-- The query resolves to {name}`distinctQuery` without subqueries. Proof sketch: the kernel
shows {name}`isPlainQuery`, and each other form of the resolution contradicts it. -/
theorem distinctResolution_eq :
    resolveStatement runContext ordersConnection.resolveState distinctCustomers =
      .ok (.query distinctQuery [], distinctAfter) := by
  have shape : isPlainQuery distinctResolution = true := by decide +kernel
  change distinctResolution = _
  unfold distinctQuery distinctAfter
  revert shape
  cases distinctResolution with
  | error => simp [isPlainQuery]
  | ok pair =>
    obtain ⟨statement, after⟩ := pair
    cases statement <;> simp [isPlainQuery]
    rename_i subqueries
    cases subqueries <;> simp

/-- The run also permits the other result {lit}`'ACME'`: a certificate that reads
{lit}`'ACME'` first passes the Level 1 check ({name}`runScriptPermits_of_check`). -/
theorem distinct_permits_upper :
    runScriptPermits runContext none 2 ordersConnection distinctCustomers []
      (Bags.Ranked.canon [Bags.Bag.ofList [[textValue "ACME"]]]) := by
  let root : Resolved.LinkedRoot distinctQuery :=
    ⟨[], .nil, by decide +kernel, by decide +kernel⟩
  let block : Resolved.BlockCertificate :=
    { distinct := some [([textValue "ACME"], []), ([textValue "acme"], [])] }
  let cert : root.tree.Cert := ((block, Resolved.CompoundChoices.sample _), (), ())
  exact runScriptPermits_of_check (subqueries := []) (after := distinctAfter) (value := 0)
    root (certificate := cert) (by decide +kernel) distinctResolution_eq (by decide +kernel)
    rfl (by decide +kernel)

end Belay.Sqlite.Model.DistinctReaderExamples
