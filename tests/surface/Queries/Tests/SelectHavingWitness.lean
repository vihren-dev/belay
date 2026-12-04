import SelectHavingCases

set_option doc.verso true
set_option sql.check false
set_option maxRecDepth 8192

/-! Acceptance case A10 of the {lit}`HAVING` rule of ADR 0027 on the database {lit}`mixed`: a
witness, the contrast of a NULL condition, and a condition on the row of a group, for which SQLite
may read either row of a group (issue #309). -/

namespace SelectHavingCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open SelectGroupCases

/-- A10 witness: for every environment, each list of rows that SQLite may give for
{name}`repeatCustomers` on {name}`mixed`, run at the initial context, is one row: the customer
{lit}`acme` with the count 2. The cell is {lit}`'acme'` or {lit}`'ACME'`, the two ways that the
orders of the group write it, as SQLite may read either row of the group. Proof sketch:
{name}`unorderedList_mem_picks` with {name}`keptLists_of_meaning`, and the kernel checks the
candidates. -/
theorem repeat_witness (env : Env) :
    (mixed.run (query repeatCustomers) env).returnsLists
      (fun rows => rows = [[("acme" : Value), 2]] ∨ rows = [[("ACME" : Value), 2]]) := by
  refine Run.query_returns_ready_catalog (schema := mixed_catalog)
    (selected := havingQuery [.first 0] 1 .nocase ["customer", "count(*)"] 1)
    (each := fun _ meaning list arr => ?_)
  rw [Bags.Ranked.arrange_canon] at arr
  obtain ⟨pick, picked, perm⟩ := keptLists_of_meaning _ _ _ _ _ meaning arr
  have member := unorderedList_mem_picks (fun group => group.map fun row =>
    if (1 : Int) < group.length then some [row.getD 1 .null, .integer group.length] else none) perm
    (fun g h => List.mem_map_of_mem (picked g h))
  generalize list = rows at member ⊢
  revert rows
  decide +kernel

/-- A {lit}`HAVING` condition that is NULL. -/
def nullHaving : Script := sql r"SELECT customer FROM orders GROUP BY customer HAVING NULL"

/-- A10 contrast: a NULL condition does not keep a group. {name}`mixed` has two groups, and for
every environment each list of rows that SQLite may give for {name}`nullHaving`, run at the
initial context, has no row. Proof sketch: {name}`unorderedList_mem_picks` with no row as the one
option of each group. -/
theorem null_having_contrast (env : Env) :
    (mixed.run (query nullHaving) env).returnsResult (· = []) := by
  refine Run.query_returns_ready_catalog (schema := mixed_catalog)
    (each := fun meant meaning => ?_)
  obtain ⟨list, arranged⟩ := Bags.Ranked.arrange_nonempty meant
  obtain ⟨certificate, _, perm⟩ := groupedLists_of_meaning rfl rfl rfl rfl rfl rfl rfl
    meaning arranged
  have empty := List.perm_nil.mp (perm.trans (.of_eq (List.filterMap_eq_nil_iff.mpr
    (fun _ _ => rfl))))
  apply (Bags.Ranked.canon_eq_nil_iff _).mpr
  rw [Bags.Ranked.card_toBag_of_arrange arranged, empty]
  rfl

/-- A {lit}`HAVING` condition on the row of a group: the customer cell compared without the
collation of the column. -/
def exactHaving : Script :=
  sql r"SELECT count(*) FROM orders GROUP BY customer
    HAVING customer = 'ACME' COLLATE BINARY"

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
({name}`havingRow_mem`) and the count ({name}`countRows_of_perm`). -/
theorem group_row_claim (env : Env) :
    (mixed.run (query exactHaving) env).returnsLists
      (fun rows => rows = [] ∨ rows = [[.integer 2]]) := by
  refine Run.query_returns_ready_catalog (selected := exactQuery)
    (schema := mixed_catalog)
    (each := fun _ meaning list arranged => ?_)
  rw [Bags.Ranked.arrange_canon] at arranged
  obtain ⟨certificate, valid, perm⟩ :=
    groupedLists_of_meaning rfl rfl rfl rfl rfl rfl rfl meaning arranged
  let option group row := if Resolved.truthy (exactCondition.eval (.bound []) row) then
    some [Value.integer (List.length (α := ResultRow) group)] else none
  have member := unorderedList_mem_picks (fun group => group.map (option group)) perm
    (fun group h => by
    let picked := (certificate.group group).havingRowOr (exactQuery.groupRow (.bound []) group)
    have inside : picked ∈ group := havingRow_mem valid group (Resolved.Query.groupRow_mem _ _
      ((keyPartition_groups _ _ _).ne_nil h))
    refine List.mem_map.mpr ⟨picked, inside, ?_⟩
    have choices := Resolved.BlockCertificate.arrangesGroups_of_valid valid group
    simp [option, exactQuery, Resolved.Query.groupRecord, countRows_of_perm (choices.2 0),
      Resolved.Query.keepsGroup, picked, Resolved.Query.groupContext]
    rfl)
  generalize list = rows at member ⊢
  revert rows
  decide +kernel

#print axioms repeat_witness
#print axioms null_having_contrast
#print axioms group_row_claim

end SelectHavingCases
