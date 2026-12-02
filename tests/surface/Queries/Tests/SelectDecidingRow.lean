import SelectExtremumCases

set_option doc.verso true
set_option sql.check false
set_option maxRecDepth 8192

/-! Contrast of acceptance case A09 (ADR 0027) on the database {lit}`mixed`: in a grouped query a
{lit}`min` call decides the row of the group from which SQLite reads the other columns
({lit}`Query.deciding`), but the model permits each row of the group for such a column. -/

namespace SelectExtremumCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open SelectGroupCases SelectCountCases
open Belay.Sqlite.Model.Bags (Bag Ranked)

/-- The grouped query whose {lit}`min` call decides the row of each group. -/
def minByCustomer : Script := sql r"SELECT customer, min(amount) FROM orders GROUP BY customer"

/-- The grouped query of the least amounts has one statement. -/
theorem minByCustomer_one : minByCustomer.statements.length = 1 := rfl

/-- The query to which {name}`minByCustomer` resolves on the catalog of {name}`orders`. -/
def minByQuery : Resolved.Query :=
  { sources := [.first 0], filter := none, aggregate := true, groupBy := [(.column 1, .nocase)],
    columns := [.scalar (.column 1), .aggregate (.min (.column 2) .binary)],
    names := ["customer", "min(amount)"], orderBy := [], offset := 0, limit := none,
    deciding := some (.min (.column 2) .binary) }

/-- The rows that a group of {name}`minByQuery` can give: the customer of a row of the group and
the amount of a row whose amount is at most the amount of each row of the group. -/
def minOptions (group : List (List Value)) : List (Option (List Value)) :=
  group.flatMap fun first => (group.filter fun least => group.all fun row =>
    (Collation.binary.compare (cell 2 least) (cell 2 row)).isLE).map fun least =>
      some [cell 1 first, cell 2 least]

/-- A09 claim on the row of a grouped {lit}`min`: on {name}`mixed`, for every environment, each list
of rows that SQLite may give for {name}`minByCustomer`, run at the initial context, is a
permutation of the group of {lit}`acme` with the least amount 5 and the group of {lit}`zeta` with
7, where the customer cell of {lit}`acme` is {lit}`'acme'` or {lit}`'ACME'`. The model permits
the customer of each row of the group. SQLite documents that a bare column of a query with one
{lit}`min` reads the row of the least value, here {lit}`'ACME'`, and native SQLite 3.51.0 gives
that row over a scan and over an index on {lit}`customer`; the model does not promise it. Proof
sketch: {name}`unorderedList_mem_picks` with {name}`minOptions`: the customer reads a row of the
group ({name}`columnRow_mem`) and the least amount is the amount of a row ({name}`min_of_valid`);
the kernel checks the candidates. -/
theorem deciding_row_contrast (env : Env) :
    (query minByCustomer minByCustomer_one).check (fun result _ => ∃ rows, result = .ok rows ∧
      ∃ customer ∈ [Value.text [97, 99, 109, 101], .text [65, 67, 77, 69]],
        rows.Perm [[customer, .integer 5], [.text [122, 101, 116, 97], .integer 7]])
      (ExecutionContext.initial mixed env) := by
  have schema : mixed.HasCatalog orders := by decide +kernel
  refine Sql.check_query_ready_catalog (selected := minByQuery) (position := 0)
    (shape := ordersShape) (catalog := orders) rfl rfl rfl schema rfl rfl (by decide +kernel)
    (by unfold Resolved.Statement.Calm; decide) rfl rfl rfl
    (Resolved.Query.overflowOutcome_of_sumFree rfl _)
    fun _ meaning list arranged _ _ => ⟨list, rfl, ?_⟩
  rw [orders_scan mixed schema] at meaning
  have notNull := ordersRows_notNull mixed schema (index := 2) (.inr rfl)
  have member := unorderedList_mem_picks rfl rfl rfl rfl rfl rfl rfl rfl minOptions
    (fun certificate valid => ⟨fun group => some [cell 1 ((certificate.group group).columnRow 0
        (minByQuery.groupRow (Resolved.EvalContext.bound []) group)),
      (Resolved.Aggregate.min (.column 2) .binary).eval (Resolved.EvalContext.bound []) group
        ((certificate.group group).columnCall 1)], fun group inGroups => ?_, fun _ => rfl⟩)
    meaning arranged
  · refine (?_ : ∀ found ∈ _, ∃ customer ∈ [Value.text [97, 99, 109, 101], .text [65, 67, 77, 69]],
      found.Perm [[customer, .integer 5], [.text [122, 101, 116, 97], .integer 7]]) list member
    decide +kernel
  · have partition := keyPartition_groups (.column 1) .nocase (ordersRows mixed)
    have inRows : ∀ row ∈ group, row ∈ ordersRows mixed := fun row inGroup =>
      partition.1.subset (List.mem_flatten_of_mem inGroups inGroup)
    obtain ⟨nullIff, spec⟩ := min_of_valid (columnCall_valid (groupChoice_valid valid group)
      (index := 1) (call := .min (.column 2) .binary) rfl)
    obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil (partition.ne_nil inGroups)
    have present : ((Resolved.Aggregate.min (.column 2) .binary).eval
        (Resolved.EvalContext.bound []) (first :: rest)
          ((certificate.group (first :: rest)).columnCall 1)).isNull = false := by
      cases isNull : ((Resolved.Aggregate.min (.column 2) .binary).eval _ _ _).isNull
      · rfl
      · exact absurd (nullIff.mp isNull _ (List.mem_map_of_mem List.mem_cons_self))
          (by simp [notNull first (inRows first List.mem_cons_self)])
    obtain ⟨found, least⟩ := spec present
    obtain ⟨row, rowIn, same⟩ := List.mem_map.mp found
    simp only [minOptions, List.mem_flatMap, List.mem_map, List.mem_filter, List.all_eq_true]
    refine ⟨_, columnRow_mem valid _ 0 (Resolved.Query.groupRow_mem _ _ (List.cons_ne_nil _ _)),
      row, ⟨rowIn, fun other inGroup => ?_⟩, by rw [← same]⟩
    have below := least _ (List.mem_map_of_mem inGroup) (notNull other (inRows other inGroup))
    rw [← same] at below
    exact below

/-- Witness of the model gap of {name}`deciding_row_contrast`: on {name}`mixed`, the meaning of
{name}`minByQuery` over the stored rows permits the result whose group of {lit}`acme` has the
customer {lit}`'acme'` of the first row next to the least amount 5 of the second row, and the
row of {lit}`zeta` with 7, in either order: the result is one tie group. SQLite reads {lit}`'ACME'`, the row of the least amount. Proof sketch: a
certificate that reads the customer of the first row of the group passes the check over the rows
({name}`Resolved.Query.checkOn`), which the kernel evaluates, and
{name}`Resolved.Query.checkOn_sound` gives a permitted result. -/
theorem deciding_row_witness :
    ∃ permitted, minByQuery.meaningOn (Resolved.EvalContext.bound [])
        (Bag.ofList (ordersRows mixed)) permitted ∧
      permitted.canon = (Ranked.ofBag (Bag.ofList [[Value.text [97, 99, 109, 101], .integer 5],
        [.text [122, 101, 116, 97], .integer 7]])).canon :=
  Resolved.Query.checkOn_sound (certificate := { groups := [(ordersRows mixed |>.take 2,
      { columnRows := [(0, (ordersRows mixed).head!)] })] }) rfl (by decide +kernel)

#print axioms deciding_row_contrast
#print axioms deciding_row_witness

end SelectExtremumCases
