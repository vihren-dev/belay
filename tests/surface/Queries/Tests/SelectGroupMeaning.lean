import SelectGroupChoices

set_option doc.verso true
set_option sql.check false
set_option maxRecDepth 8192

/-! Support of the A07 and A10 acceptance cases of ADR 0027 over the meaning of a query
({lit}`Resolved.Query.meaningOn`): the lists that take one option of each group ({lit}`picks`), the
candidates of the lists of a grouped query without order, the count query of a grouping term, the
lists that its meaning permits, and the finite list of candidates for these lists. -/

namespace SelectGroupCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database

/-- The lists that take, for each group in order, one of the options of the group, where an
option can be no row: for no group the empty list, else for each option of the first group the
option before each list of the other groups. -/
def picks (options : List (List Value) → List (Option (List Value))) :
    List (List (List Value)) → List (List (List Value))
  | [] => [[]]
  | group :: rest =>
    (options group).flatMap fun option => (picks options rest).map (option.toList ++ ·)

/-- For every function of options, groups and choice {lit}`choose` of an option of each group,
the chosen options of the groups, without the groups whose option is no row, are one of
{name}`picks`. Proof sketch: induction on the groups. -/
theorem mem_picks (options : List (List Value) → List (Option (List Value)))
    (groups : List (List (List Value))) {choose : List (List Value) → Option (List Value)}
    (chosen : ∀ group ∈ groups, choose group ∈ options group) :
    groups.filterMap choose ∈ picks options groups := by
  induction groups with
  | nil => simp [picks]
  | cons group rest step =>
    simp only [picks, List.mem_flatMap, List.mem_map]
    refine ⟨choose group, chosen group List.mem_cons_self, _,
      step fun other member => chosen other (List.mem_cons_of_mem _ member), ?_⟩
    cases picked : choose group <;> simp [picked]

/-- Candidate rule of a grouped query without order: for every query with the premises of
{name}`groupedLists_of_meaning`, function of options of a group, rows, result that the meaning
permits in the context without parameters and list {lit}`L` that the result permits, when each
certificate that is valid for the query over the rows has a choice {lit}`choose` of an option of
each group by the term such that, for each group, the row of the group that {lit}`HAVING` keeps,
or no row, is the chosen option: {lit}`L` is a permutation ({name}`Bags.permutationsOf`) of one of
the {name}`picks` of the options over the groups. Proof sketch: {name}`groupedLists_of_meaning`
and {name}`mem_picks`. -/
theorem unorderedList_mem_picks {query window : Resolved.Query} {term : Resolved.Expr}
    {collation : Collation} (aggregate : query.aggregate = true)
    (grouped : query.groupBy = [(term, collation)]) (noFilter : query.filter = none)
    (noDistinct : query.distinct = none) (single : query.compound = none)
    (found : query.bindWindow [] = some window) (offset : window.offset = 0)
    (limit : window.limit = none) (options : List (List Value) → List (Option (List Value)))
    {rows L : List (List Value)} {result : Bags.Ranked (List Value)}
    (chosen : ∀ certificate : Resolved.BlockCertificate,
      certificate.Valid (Resolved.EvalContext.bound []) query rows →
      ∃ choose : List (List Value) → Option (List Value), (∀ group ∈ Resolved.groups
          (Resolved.EvalContext.bound []) [(term, collation)] rows, choose group ∈ options group) ∧
        ∀ group, (if query.keepsGroup (Resolved.EvalContext.bound []) group
            (certificate.group group) then some (query.groupRecord (Resolved.EvalContext.bound [])
              group (certificate.group group)).1 else none) = choose group)
    (permitted : query.meaningOn (Resolved.EvalContext.bound []) (Bags.Bag.ofList rows) result)
    (arranged : result.arrange L) :
    L ∈ (picks options (Resolved.groups (Resolved.EvalContext.bound []) [(term, collation)]
      rows)).flatMap Bags.permutationsOf := by
  obtain ⟨certificate, valid, perm⟩ := groupedLists_of_meaning aggregate grouped noFilter
    noDistinct single found offset limit permitted arranged
  obtain ⟨choose, picked, same⟩ := chosen certificate valid
  simp only [same] at perm
  exact List.mem_flatMap.mpr ⟨_, mem_picks options _ picked, Bags.mem_permutationsOf.mpr perm⟩

/-- For every image of a row of a group and choice {lit}`pick` of a row of each group of a list
of groups, the image of the chosen row of each group of the list is one of the images of the rows
of the group. Proof sketch: {name}`List.mem_map_of_mem`. -/
theorem image_mem_options (image : List (List Value) → List Value → Option (List Value))
    {groups : List (List (List Value))} {pick : List (List Value) → List Value}
    (picked : ∀ group ∈ groups, pick group ∈ group) :
    ∀ group ∈ groups, image group (pick group) ∈ group.map (image group) :=
  fun group member => List.mem_map_of_mem (picked group member)

/-- The count query of a grouping term: the rows of the table at catalog position 0 grouped by the
term under the collation, with the term's value and {lit}`count(*)` of each group, sorted by the
count, descending. -/
def countQuery (term : Resolved.Expr) (collation : Collation) (names : List String) :
    Resolved.Query :=
  { sources := [.first 0], filter := none, aggregate := true, groupBy := [(term, collation)],
    columns := [.scalar term, .aggregate .countRows], names,
    orderBy := [{ key := .output 1, descending := true }], offset := 0, limit := none }

/-- Group rule of A07 for every term, over the meaning: for every grouping term, collation, names,
rows, result that the meaning of the count query of the term ({name}`countQuery`) permits on the
bag of the rows in the context without parameters ({name}`Resolved.Query.meaningOn`), and list
{lit}`L` that the result permits ({name}`Bags.Ranked.arrange`), there are groups {lit}`moved` such
that
- they are a permutation of the groups of the rows by the term ({name}`Resolved.groups`);
- some choice {lit}`pick` of one row of each group gives {lit}`L`: for each group, the term's
  value on its row and the number of its rows;
- no group has fewer rows than a later group.

Proof sketch: {name}`Resolved.Query.exists_sorted_perm_of_meaningOn` gives a certificate and the
sorted records, a permutation of the records of the groups with the choices of the certificate
({name}`uniqueRecords_grouped`); {name}`Resolved.exists_perm_map_eq` moves the groups into the
order of {lit}`L`; the row of a column is in its group ({name}`columnRow_mem`), and the count is
the size of the group ({name}`countRows_columnCall`). -/
theorem countLists_of_meaning (term : Resolved.Expr) (collation : Collation) (names : List String)
    {rows L : List (List Value)} {result : Bags.Ranked (List Value)}
    (permitted : (countQuery term collation names).meaningOn (Resolved.EvalContext.bound [])
      (Bags.Bag.ofList rows) result)
    (arranged : result.arrange L) :
    ∃ moved : List (List (List Value)),
      moved.Perm (Resolved.groups (Resolved.EvalContext.bound []) [(term, collation)] rows) ∧
      (∃ pick : List (List Value) → List Value, (∀ group ∈ moved, pick group ∈ group) ∧
        L = moved.map fun group =>
          [term.eval (Resolved.EvalContext.bound []) (pick group), .integer group.length]) ∧
      moved.Pairwise fun earlier later => later.length ≤ earlier.length := by
  obtain ⟨certificate, valid, ordered, perm, sorted, rfl⟩ :=
    Resolved.Query.exists_sorted_perm_of_meaningOn rfl rfl rfl rfl permitted arranged
  rw [uniqueRecords_grouped rfl rfl rfl rfl rfl] at perm
  simp only [show ∀ group choice, (countQuery term collation names).keepsGroup
    (Resolved.EvalContext.bound []) group choice = true from fun _ _ => rfl, ↓reduceIte,
    List.filterMap_eq_map'] at perm
  obtain ⟨moved, movedPerm, rfl⟩ := Resolved.exists_perm_map_eq _ perm
  have partition := (keyPartition_groups term collation rows).perm movedPerm
  have count := countRows_columnCall valid
  refine ⟨moved, movedPerm, ⟨fun group => (certificate.group group).columnRow 0
    ((countQuery term collation names).groupRow (Resolved.EvalContext.bound []) group),
    fun group member => columnRow_mem valid group 0
      (Resolved.Query.groupRow_mem _ _ (partition.ne_nil member)), ?_⟩, ?_⟩
  · simp only [List.map_map]
    refine List.map_congr_left fun group _ => ?_
    simp [Resolved.Query.groupRecord, countQuery, count, Resolved.Query.groupContext,
      Resolved.Query.firstRowColumns]
    rfl
  · rw [List.pairwise_map] at sorted
    refine sorted.imp fun {earlier later} le => ?_
    have isLE : (compare (later.length : Int) earlier.length).isLE = true := by
      simpa [Resolved.Query.groupRecord, countQuery, Resolved.compareSort, Resolved.compareTerm,
        Collation.compare_integer, count] using le
    exact Int.ofNat_le.mp (Int.isLE_compare.mp isLE)

/-- For every term, collation, names and rows, the count query overflows in no arrangement
({name}`Resolved.Query.overflowOutcome`): it calls no {lit}`sum`. Proof sketch:
{name}`Resolved.Query.overflowOutcome_of_sumFree`. -/
theorem countQuery_noOverflow (term : Resolved.Expr) (collation : Collation) (names : List String)
    (rows : List (List Value)) :
    (countQuery term collation names).overflowOutcome (Resolved.EvalContext.bound []) rows =
      some false :=
  Resolved.Query.overflowOutcome_of_sumFree rfl rows

/-- The candidates of the lists of the count query of a grouping term over rows: for each order
of the groups by the term ({name}`Resolved.groups`) in which no group has fewer rows than a later
group, the lists of {name}`picks` of the term's value and the count of each group. -/
def countCandidates (term : Resolved.Expr) (collation : Collation) (rows : List (List Value)) :
    List (List (List Value)) :=
  ((Bags.permutationsOf (Resolved.groups (Resolved.EvalContext.bound []) [(term, collation)]
    rows)).filter fun moved =>
      decide (moved.Pairwise fun earlier later => later.length ≤ earlier.length)).flatMap
    (picks fun group => group.map fun row => some [term.eval (Resolved.EvalContext.bound []) row,
      .integer group.length])

/-- For every grouping term, collation, names, rows, result that the meaning of the count query
permits and list {lit}`L` that the result permits, {lit}`L` is one of {name}`countCandidates`.
Proof sketch: {name}`countLists_of_meaning` and {name}`mem_picks`. -/
theorem countList_mem_candidates (term : Resolved.Expr) (collation : Collation)
    (names : List String) {rows L : List (List Value)} {result : Bags.Ranked (List Value)}
    (permitted : (countQuery term collation names).meaningOn (Resolved.EvalContext.bound [])
      (Bags.Bag.ofList rows) result)
    (arranged : result.arrange L) :
    L ∈ countCandidates term collation rows := by
  obtain ⟨moved, perm, ⟨pick, picked, rfl⟩, sorted⟩ :=
    countLists_of_meaning term collation names permitted arranged
  have chosen := mem_picks (fun group => group.map fun row =>
    some [term.eval (Resolved.EvalContext.bound []) row, .integer group.length]) moved
    (image_mem_options _ picked)
  rw [List.filterMap_eq_map'] at chosen
  exact List.mem_flatMap.mpr ⟨moved, List.mem_filter.mpr ⟨Bags.mem_permutationsOf.mpr perm,
    decide_eq_true sorted⟩, chosen⟩

end SelectGroupCases
