import SelectHavingCases

set_option doc.verso true
set_option sql.check false
set_option maxRecDepth 8192

/-! Acceptance case A10 of the {lit}`HAVING` rule of ADR 0027 on the database {lit}`mixed`: a
witness, the contrast of a NULL condition, and a condition on the row of a group, for which
SQLite may read either row of a group (issue #309). -/

namespace SelectHavingCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open SelectGroupCases

/-- A10 witness: for every environment, each list of rows that SQLite may give for
{name}`repeatCustomers` on {name}`mixed`, run at the initial context, is one row: the customer
{lit}`acme` with the count 2. The cell is {lit}`'acme'` or {lit}`'ACME'`, the two ways that the
orders of the group write it, as SQLite may read either row of the group. Proof sketch:
{name}`unorderedList_mem_picks` with {name}`keptChoice`, and the kernel checks the candidates. -/
theorem repeat_witness (env : Env) :
    (query repeatCustomers repeatCustomers_one).check (fun result _ =>
      result = .ok [[.text [97, 99, 109, 101], .integer 2]] ∨
      result = .ok [[.text [65, 67, 77, 69], .integer 2]])
      (ExecutionContext.initial mixed env) := by
  refine Sql.check_query_ready_catalog
    (selected := havingQuery 1 .nocase ["customer", "count(*)"] 1) (position := 0)
    (shape := ordersShape) (catalog := orders) rfl rfl rfl (by decide +kernel) rfl rfl
    (by decide +kernel) (by unfold Resolved.Statement.Calm; decide) rfl rfl rfl
    (Resolved.Query.overflowOutcome_of_sumFree rfl _) fun _ meaning list arranged _ _ => ?_
  have member := unorderedList_mem_picks rfl rfl rfl rfl rfl rfl rfl rfl (fun group =>
      group.map fun row => if (1 : Int) < group.length then
        some [row.getD 1 .null, .integer group.length] else none)
    (fun certificate valid =>
      have ⟨_, picked, same⟩ := keptChoice 1 .nocase _ 1 certificate valid
      ⟨_, image_mem_options _ picked, same⟩) meaning arranged
  refine ((?_ : ∀ found ∈ _, found = [[.text [97, 99, 109, 101], .integer 2]] ∨
    found = [[.text [65, 67, 77, 69], .integer 2]]) list member).imp (congrArg _) (congrArg _)
  decide +kernel

/-- A {lit}`HAVING` condition that is NULL. -/
def nullHaving : Script := sql r"SELECT customer FROM orders GROUP BY customer HAVING NULL"

/-- The NULL-condition query has one statement. -/
theorem nullHaving_one : nullHaving.statements.length = 1 := rfl

/-- The query to which {name}`nullHaving` resolves on the catalog of {name}`orders`. -/
def nullQuery : Resolved.Query :=
  { sources := [.first 0], filter := none, aggregate := true, groupBy := [(.column 1, .nocase)],
    columns := [.scalar (.column 1)], names := ["customer"], orderBy := [], offset := 0,
    limit := none, having := some (.literal .null) }

/-- A10 contrast: a NULL condition does not keep a group. {name}`mixed` has two groups, and for
every environment each list of rows that SQLite may give for {name}`nullHaving`, run at the initial
context, has no row. Proof sketch: {name}`unorderedList_mem_picks` with no row as the one option
of each group. -/
theorem null_having_contrast (env : Env) :
    (query nullHaving nullHaving_one).check (fun result _ => result = .ok [])
      (ExecutionContext.initial mixed env) := by
  refine Sql.check_query_ready_catalog (selected := nullQuery) (position := 0)
    (shape := ordersShape) (catalog := orders) rfl rfl rfl (by decide +kernel) rfl rfl
    (by decide +kernel) (by unfold Resolved.Statement.Calm; decide) rfl rfl rfl
    (Resolved.Query.overflowOutcome_of_sumFree rfl _) fun _ meaning list arranged _ _ => ?_
  have member := unorderedList_mem_picks rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => [none])
    (fun _ _ => ⟨fun _ => none, fun _ _ => List.mem_singleton_self _, fun _ => rfl⟩) meaning
    arranged
  refine congrArg _ ((?_ : ∀ found ∈ _, found = []) list member)
  decide +kernel

/-- A {lit}`HAVING` condition on the row of a group: the customer cell compared without the
collation of the column. -/
def exactHaving : Script :=
  sql r"SELECT count(*) FROM orders GROUP BY customer
    HAVING customer = 'ACME' COLLATE BINARY"

/-- The row-condition query has one statement. -/
theorem exactHaving_one : exactHaving.statements.length = 1 := rfl

/-- The condition of {name}`exactHaving`: the customer cell equals {lit}`'ACME'` under
{lit}`BINARY`. -/
def exactCondition : Resolved.Expr :=
  .compare .eq (some .text) (.column 1) (.literal (.text [65, 67, 77, 69])) .binary

/-- The query to which {name}`exactHaving` resolves on the catalog of {name}`orders`. -/
def exactQuery : Resolved.Query :=
  { sources := [.first 0], filter := none, aggregate := true, groupBy := [(.column 1, .nocase)],
    columns := [.aggregate .countRows], names := ["count(*)"], orderBy := [], offset := 0,
    limit := none, having := some exactCondition }

/-- A10 claim on the row of a group: a condition on the row of a group reads a row of the group
that SQLite chooses. On {name}`mixed`, for every environment, each list of rows that SQLite may
give for {name}`exactHaving`, run at the initial context, is empty or the one row of the count 2:
the condition is true for the order of {lit}`acme` written {lit}`'ACME'` and false for the other
orders. Native SQLite 3.51.0 gives the empty result over a full scan and over an index on
{lit}`customer`, but SQLite does not promise which row of a group a condition reads (issue #309).
Proof sketch: {name}`unorderedList_mem_picks` with the row of {lit}`HAVING`
({name}`havingRow_mem`) and the count ({name}`countRows_columnCall`). -/
theorem group_row_claim (env : Env) :
    (query exactHaving exactHaving_one).check
      (fun result _ => result = .ok [] ∨ result = .ok [[.integer 2]])
      (ExecutionContext.initial mixed env) := by
  refine Sql.check_query_ready_catalog (selected := exactQuery) (position := 0)
    (shape := ordersShape) (catalog := orders) rfl rfl rfl (by decide +kernel) rfl rfl
    (by decide +kernel) (by unfold Resolved.Statement.Calm; decide) rfl rfl rfl
    (Resolved.Query.overflowOutcome_of_sumFree rfl _) fun _ meaning list arranged _ _ => ?_
  have member := unorderedList_mem_picks rfl rfl rfl rfl rfl rfl rfl rfl
    (fun group => group.map fun row =>
      if Resolved.truthy (exactCondition.eval (Resolved.EvalContext.bound []) row) then
        some [.integer group.length] else none)
    (fun certificate valid => ⟨_, image_mem_options (fun group row =>
      if Resolved.truthy (exactCondition.eval (Resolved.EvalContext.bound []) row) then
        some [.integer group.length] else none) (pick := fun group =>
          (certificate.group group).havingRowOr
            (exactQuery.groupRow (Resolved.EvalContext.bound []) group)) fun group member =>
      havingRow_mem valid group (Resolved.Query.groupRow_mem _ _
        ((keyPartition_groups _ _ _).ne_nil member)), fun group => by
      have record : (exactQuery.groupRecord (Resolved.EvalContext.bound []) group
          (certificate.group group)).1 = [.integer group.length] := by
        simp [Resolved.Query.groupRecord, exactQuery, List.zipIdx, countRows_columnCall valid]
      rw [record]
      rfl⟩) meaning arranged
  refine ((?_ : ∀ found ∈ _, found = [] ∨ found = [[.integer 2]]) list member).imp
    (congrArg _) (congrArg _)
  decide +kernel

#print axioms repeat_witness
#print axioms null_having_contrast
#print axioms group_row_claim

end SelectHavingCases
