import SelectGroupSupport

set_option doc.verso true
set_option sql.check false
set_option maxRecDepth 8192

/-! Support of the A07 and A10 acceptance cases of ADR 0027 over the meaning of a query
({lit}`Resolved.Query.meaningOn`): the records of a query with one grouping term, the rows and
counts that the choices of a valid certificate give for a group, and the lists that the meaning
of such a query permits. -/

namespace SelectGroupCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database

/-- Record rule of a grouped query: for every context, aggregate query with one grouping term, no
{lit}`WHERE`, no {lit}`DISTINCT` and no compound, rows and certificate, the records of the query
with the certificate ({name}`Resolved.Query.uniqueRecords`) are, for each group by the term that
{lit}`HAVING` keeps with the choices of the certificate for the group
({name}`Resolved.BlockCertificate.group`), the record of the group with these choices
({name}`Resolved.Query.groupRecord`). Proof sketch: {name}`Resolved.filtered_of_filter_none` and
{name}`Resolved.queryGroups_grouped`. -/
theorem uniqueRecords_grouped {context : Resolved.EvalContext} {query : Resolved.Query}
    {term : Resolved.Expr} {collation : Collation} (aggregate : query.aggregate = true)
    (grouped : query.groupBy = [(term, collation)]) (noFilter : query.filter = none)
    (noDistinct : query.distinct = none) (single : query.compound = none)
    (rows : List (List Value)) (certificate : Resolved.BlockCertificate) :
    query.uniqueRecords context rows certificate =
      (Resolved.groups context [(term, collation)] rows).filterMap fun group =>
        if query.keepsGroup context group (certificate.group group) then
          some (query.groupRecord context group (certificate.group group))
        else none := by
  rw [Resolved.Query.uniqueRecords, single]
  dsimp only
  rw [noDistinct, Resolved.filtered_of_filter_none _ noFilter]
  unfold Resolved.records
  rw [Resolved.queryGroups_grouped _ (by simp [grouped]), grouped]
  simp [aggregate]


/-- For every context, query, rows, certificate that is valid for the query over the rows
({name}`Resolved.BlockCertificate.Valid`) and group: the choices of the certificate for the group
({name}`Resolved.BlockCertificate.group`) are valid for the group. Proof sketch:
{name}`Resolved.BlockCertificate.group_valid`. -/
theorem groupChoice_valid {context : Resolved.EvalContext} {query : Resolved.Query}
    {rows : List (List Value)} {certificate : Resolved.BlockCertificate}
    (valid : certificate.Valid context query rows) (group : List (List Value)) :
    (certificate.group group).Valid context query group :=
  (Resolved.GroupCertificate.valid_iff ..).mp (Resolved.BlockCertificate.group_valid
    (fun entry found => (Resolved.GroupCertificate.valid_iff ..).mpr (valid.1 entry found).2.2.2)
    group)

/-- For every context, query, rows and valid certificate, group, position of a result column and
row of the group: the row that the choices of the certificate for the group give to the column
({name}`Resolved.GroupCertificate.columnRow`) is a row of the group. Proof sketch: without an
entry the row is the given one; an entry of a valid choice is a row of the group. -/
theorem columnRow_mem {context : Resolved.EvalContext} {query : Resolved.Query}
    {rows : List (List Value)} {certificate : Resolved.BlockCertificate}
    (valid : certificate.Valid context query rows) (group : List (List Value)) (index : Nat)
    {row : List Value} (member : row ∈ group) :
    (certificate.group group).columnRow index row ∈ group := by
  unfold Resolved.GroupCertificate.columnRow
  cases found : (certificate.group group).columnRows.lookup index with
  | none => simpa using member
  | some chosen =>
    exact ((groupChoice_valid valid group).2.2.1 _ (Resolved.mem_of_lookup_eq_some found)).2

/-- For every context, query, rows and valid certificate, group and row of the group: the row
that the choices of the certificate for the group give to {lit}`HAVING`
({name}`Resolved.GroupCertificate.havingRowOr`) is a row of the group. Proof sketch: as
{name}`columnRow_mem`. -/
theorem havingRow_mem {context : Resolved.EvalContext} {query : Resolved.Query}
    {rows : List (List Value)} {certificate : Resolved.BlockCertificate}
    (valid : certificate.Valid context query rows) (group : List (List Value))
    {row : List Value} (member : row ∈ group) :
    (certificate.group group).havingRowOr row ∈ group := by
  unfold Resolved.GroupCertificate.havingRowOr
  cases found : (certificate.group group).havingRow with
  | none => simpa using member
  | some chosen => exact ((groupChoice_valid valid group).2.2.2.1 chosen (by simp [found])).2

/-- For every context, group, aggregate call and choice that is valid for the call over the group
({name}`Resolved.CallChoice.Valid`): {lit}`count(*)` over the group with the choice is the number
of rows of the group. Proof sketch: a valid choice arranges the rows in a permutation of the
group. -/
theorem countRows_of_valid {context : Resolved.EvalContext} {group : List (List Value)}
    {call : Resolved.Aggregate} {choice : Resolved.CallChoice}
    (valid : choice.Valid context group call) :
    Resolved.Aggregate.countRows.eval context group choice = .integer group.length := by
  simp only [Resolved.Aggregate.eval, Resolved.CallChoice.arrange]
  cases picked : choice.rows with
  | none => rfl
  | some order => simp only [Option.getD_some, (valid.1 order picked).length_eq]

/-- For every context, query, rows and valid certificate, group and position of a result column:
{lit}`count(*)` over the group with the choice of the certificate for the column
({name}`Resolved.GroupCertificate.columnCall`) is the number of rows of the group. Proof sketch:
{name}`countRows_of_valid`. -/
theorem countRows_columnCall {context : Resolved.EvalContext} {query : Resolved.Query}
    {rows : List (List Value)} {certificate : Resolved.BlockCertificate}
    (valid : certificate.Valid context query rows) (group : List (List Value)) (index : Nat) :
    Resolved.Aggregate.countRows.eval context group
      ((certificate.group group).columnCall index) = .integer group.length := by
  unfold Resolved.GroupCertificate.columnCall
  cases found : (certificate.group group).columns.lookup index with
  | none => rfl
  | some call =>
    obtain ⟨_, _, choice⟩ :=
      (groupChoice_valid valid group).2.1 _ (Resolved.mem_of_lookup_eq_some found)
    simp only [Option.getD_some]
    exact countRows_of_valid choice

/-- For every context, query, rows and valid certificate, group and aggregate call:
{lit}`count(*)` over the group with the choice of the certificate for the call
({name}`Resolved.GroupCertificate.call`) is the number of rows of the group. Proof sketch:
{name}`countRows_of_valid`. -/
theorem countRows_call {context : Resolved.EvalContext} {query : Resolved.Query}
    {rows : List (List Value)} {certificate : Resolved.BlockCertificate}
    (valid : certificate.Valid context query rows) (group : List (List Value))
    (call : Resolved.Aggregate) :
    Resolved.Aggregate.countRows.eval context group ((certificate.group group).call call) =
      .integer group.length := by
  unfold Resolved.GroupCertificate.call
  cases found : (certificate.group group).calls.lookup call with
  | none => rfl
  | some chosen =>
    simp only [Option.getD_some]
    exact countRows_of_valid
      ((groupChoice_valid valid group).1 _ (Resolved.mem_of_lookup_eq_some found)).2

/-- List rule of a grouped query without order: for every query with the premises of
{name}`uniqueRecords_grouped` whose window ({name}`Resolved.Query.bindWindow`) has no
{lit}`OFFSET` and no {lit}`LIMIT`, rows, result that the meaning permits in the context without
parameters and list {lit}`L` that the result permits, some certificate is valid for the query over
the rows, and {lit}`L` is a permutation of the result rows of the groups by the term that
{lit}`HAVING` keeps with the choices of the certificate. Proof sketch:
{name}`Resolved.Query.exists_sorted_perm_of_meaningOn` and {name}`uniqueRecords_grouped`. -/
theorem groupedLists_of_meaning {query window : Resolved.Query} {term : Resolved.Expr}
    {collation : Collation} (aggregate : query.aggregate = true)
    (grouped : query.groupBy = [(term, collation)]) (noFilter : query.filter = none)
    (noDistinct : query.distinct = none) (single : query.compound = none)
    (found : query.bindWindow [] = some window) (offset : window.offset = 0)
    (limit : window.limit = none) {rows L : List (List Value)} {result : Bags.Ranked (List Value)}
    (permitted : query.meaningOn (Resolved.EvalContext.bound []) (Bags.Bag.ofList rows) result)
    (arranged : result.arrange L) :
    ∃ certificate : Resolved.BlockCertificate,
      certificate.Valid (Resolved.EvalContext.bound []) query rows ∧
      L.Perm ((Resolved.groups (Resolved.EvalContext.bound []) [(term, collation)] rows).filterMap
        fun group => if query.keepsGroup (Resolved.EvalContext.bound []) group
            (certificate.group group) then
          some (query.groupRecord (Resolved.EvalContext.bound []) group (certificate.group group)).1
        else none) := by
  obtain ⟨certificate, valid, ordered, perm, -, rfl⟩ :=
    Resolved.Query.exists_sorted_perm_of_meaningOn single found offset limit permitted arranged
  rw [uniqueRecords_grouped aggregate grouped noFilter noDistinct single] at perm
  refine ⟨certificate, valid, (perm.map Prod.fst).trans (.of_eq ?_)⟩
  rw [List.map_filterMap]
  congr 1
  funext group
  split <;> rfl

end SelectGroupCases
