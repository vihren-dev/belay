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

/-- The query to which {name}`minByCustomer` resolves on the catalog of {name}`orders`. -/
def minByQuery : Resolved.Query :=
  { sources := [.first 0], filter := none, aggregate := true, groupBy := [(.column 1, .nocase)],
    columns := [.scalar (.column 1), .aggregate (.min (.column 2) .binary)],
    names := ["customer", "min(amount)"], orderBy := [], offset := 0, limit := none,
    deciding := some (.min (.column 2) .binary) }

/-- The rows that a group of {name}`minByQuery` can give: the customer of a row of the group and
the amount of a row whose amount is at most the amount of each row of the group. -/
def minOptions (group : List (List Value)) : List (Option (List Value)) :=
  let amounts := group.map (cell 2)
  group.flatMap fun row => ((.null :: amounts).filter
    (Resolved.inExtremumClass Collation.binary.compare amounts)).map fun least =>
      some [cell 1 row, least]

/-- A09 claim on the row of a grouped {lit}`min`: on {name}`mixed`, for every environment, each
list of rows that SQLite may give for {name}`minByCustomer`, run at the initial context, is a
permutation of the group of {lit}`acme` with the least amount 5 and the group of {lit}`zeta` with
7, where the customer cell of {lit}`acme` is {lit}`'acme'` or {lit}`'ACME'`. The model permits the
customer of each row of the group. SQLite documents that a bare column of a query with one
{lit}`min` reads the row of the least value, here {lit}`'ACME'`, and native SQLite 3.51.0 gives
that row over a scan and over an index on {lit}`customer`; the model does not promise it. Proof
sketch: {name}`unorderedList_mem_picks` with {name}`minOptions`: the customer reads a row of the
group ({name}`columnRow_mem`) and the least amount is the amount of a row ({name}`min_class`); the
kernel checks the candidates. -/
theorem deciding_row_contrast (env : Env) :
    (mixed.run (query minByCustomer) env).returnsLists fun rows =>
      ∃ customer ∈ [("acme" : Value), "ACME"],
        rows.Perm [[customer, .integer 5], ["zeta", .integer 7]] := by
  refine Run.query_returns_ready_catalog (selected := minByQuery) (schema := mixed_catalog)
    (each := fun _ meaning list arranged => ?_)
  rw [Bags.Ranked.arrange_canon] at arranged
  rw [orders_scan mixed mixed_catalog] at meaning
  obtain ⟨certificate, valid, perm⟩ :=
    groupedLists_of_meaning rfl rfl rfl rfl rfl rfl rfl meaning arranged
  have member := unorderedList_mem_picks minOptions perm (fun group inGroups => ?_)
  · generalize list = rows at member ⊢
    revert rows
    decide +kernel
  · have partition := keyPartition_groups (context := .bound []) (.column 1) .nocase
      (ordersRows mixed)
    have least := min_class (columnCall_valid (groupChoice_valid valid group)
      (index := 1) (call := .min (.column 2) .binary) rfl)
    have member := (Resolved.inExtremumClass_iff_compare ..).mp least
    simp only [minOptions, List.mem_flatMap, List.mem_map, List.mem_filter]
    refine ⟨_, columnRow_mem valid _ 0 (Resolved.Query.groupRow_mem (.bound []) minByQuery
      (partition.ne_nil inGroups)), _, ⟨?_, least⟩, rfl⟩
    exact List.mem_cons.mpr (member.imp And.left And.left)

/-- Witness of the model gap of {name}`deciding_row_contrast`: on {name}`mixed`, the meaning of
{name}`minByQuery` over the stored rows permits the result whose group of {lit}`acme` has the
customer {lit}`'acme'` of the first row next to the least amount 5 of the second row, and the row
of {lit}`zeta` with 7, in either order: the result is one tie group. SQLite reads {lit}`'ACME'`,
the row of the least amount. Proof sketch: a certificate that reads the customer of the first row
of the group passes the check over the rows ({name}`Resolved.Query.checkOn`), which the kernel
evaluates, and {name}`Resolved.Query.checkOn_sound` gives a permitted result. -/
theorem deciding_row_witness :
    ∃ permitted, minByQuery.meaningOn (Resolved.EvalContext.bound [])
        (Bag.ofList (ordersRows mixed)) permitted ∧
      permitted.canon = (Ranked.ofBag (Bag.ofList [[("acme" : Value), .integer 5],
        ["zeta", .integer 7]])).canon :=
  Resolved.Query.checkOn_sound (certificate := { groups := [(ordersRows mixed |>.take 2,
      { columnRows := [(0, (ordersRows mixed).head!)] })] }) rfl (by decide +kernel)

#print axioms deciding_row_contrast
#print axioms deciding_row_witness

end SelectExtremumCases
