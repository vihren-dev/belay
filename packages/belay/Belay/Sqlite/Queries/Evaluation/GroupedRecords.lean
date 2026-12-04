import Belay.Sqlite.Model

set_option doc.verso true

/-! Read the choices of a valid group certificate and the output records of an aggregate block.
These laws connect a grouped result to its retained rows and an aggregate column to its value. -/

namespace Belay.Sqlite
open Model Model.Resolved

/-- For every context, query, group, choices that are valid for the group
({name}`GroupCertificate.Valid`), position of a result column and aggregate call of the column:
the choice of the column ({name}`GroupCertificate.columnCall`) is valid for the call over the
group. Proof sketch: the default choice is valid; an entry of valid choices is valid for the call
of its column. -/
theorem columnCall_valid {context : EvalContext} {query : Query}
    {group : List ResultRow} {choice : GroupCertificate}
    (valid : choice.Valid context query group) {index : Nat} {call : Aggregate}
    (column : query.columns[index]? = some (.aggregate call)) :
    (choice.columnCall index).Valid context group call := by
  unfold GroupCertificate.columnCall
  cases found : choice.columns.lookup index with
  | none => exact ⟨by simp, by simp⟩
  | some chosen =>
    obtain ⟨other, atIndex, chosenValid⟩ := valid.2.1 _ (mem_of_lookup_eq_some found)
    rw [column] at atIndex
    cases atIndex
    exact chosenValid


/-- If every result column is an aggregate call and all valid choices for each call give its
specified value, the record contains those values in column order. The order keys can use other
expressions. Proof sketch: each column gets a valid choice by {name}`columnCall_valid`. Apply the
hypothesis to each indexed call. -/
theorem aggregate_record {context : EvalContext} {query : Query}
    {group : List ResultRow} {choice : GroupCertificate}
    (valid : choice.Valid context query group) (calls : List Aggregate)
    (columns : query.columns = calls.map .aggregate) (value : Aggregate → Value)
    (fixed : ∀ call ∈ calls, ∀ c : CallChoice, c.Valid context group call →
      call.eval context group c = value call) :
    (query.groupRecord context group choice).1 = calls.map value := by
  simp only [Query.groupRecord, columns, List.zipIdx_map, List.map_map]
  conv => rhs; rw [← List.zipIdx_map_fst 0 calls, List.map_map]
  apply List.map_congr_left
  rintro ⟨call, i⟩ member
  exact fixed call (List.fst_mem_of_mem_zipIdx member) _ (columnCall_valid valid (index := i)
    (by rw [columns, List.getElem?_map, List.mk_mem_zipIdx_iff_getElem?.mp member]; rfl))

/-- COUNT of all rows gives the size of the original group whenever the choice arranges those rows
in a permutation. Proof sketch: permutations preserve length. -/
theorem countRows_of_perm {context : EvalContext} {group : List ResultRow}
    {choice : CallChoice} (perm : (choice.arrange group).Perm group) :
    Aggregate.countRows.eval context group choice = .integer group.length :=
  congrArg (fun n : Nat => Value.integer n) perm.length_eq

section
variable {context : EvalContext} {query : Query} {rows : List ResultRow}
variable {certificate : BlockCertificate} (valid : certificate.Valid context query rows)
variable (group : List ResultRow)
include valid group

/-- For every context, query, rows, certificate that is valid for the query over the rows
({name}`BlockCertificate.Valid`) and group: the choices of the certificate for the group
({name}`BlockCertificate.group`) are valid for the group. Proof sketch:
{name}`BlockCertificate.group_valid`. -/
theorem groupChoice_valid :
    (certificate.group group).Valid context query group :=
  (GroupCertificate.valid_iff ..).mp (BlockCertificate.group_valid
    (fun entry found => (GroupCertificate.valid_iff ..).mpr (valid.1 entry found).2.2.2)
    group)

/-- For every context, query, rows and valid certificate, group, position of a result column and
row of the group: the row that the choices of the certificate for the group give to the column
({name}`GroupCertificate.columnRow`) is a row of the group. Proof sketch: without an entry the row
is the given one; an entry of a valid choice is a row of the group. -/
theorem columnRow_mem (index : Nat)
    {row : ResultRow} (member : row ∈ group) :
    (certificate.group group).columnRow index row ∈ group := by
  unfold GroupCertificate.columnRow
  cases found : (certificate.group group).columnRows.lookup index with
  | none => simpa using member
  | some chosen =>
    exact ((groupChoice_valid valid group).2.2.1 _ (mem_of_lookup_eq_some found)).2

/-- For every context, query, rows and valid certificate, group and row of the group: the row that
the choices of the certificate for the group give to {lit}`HAVING`
({name}`GroupCertificate.havingRowOr`) is a row of the group. Proof sketch: as
{name}`columnRow_mem`. -/
theorem havingRow_mem
    {row : ResultRow} (member : row ∈ group) :
    (certificate.group group).havingRowOr row ∈ group := by
  unfold GroupCertificate.havingRowOr
  cases found : (certificate.group group).havingRow with
  | none => simpa using member
  | some chosen => exact ((groupChoice_valid valid group).2.2.2.1 chosen (by simp [found])).2


end

/-- In any context, consider an aggregate block without DISTINCT, compound, filter or window cut.
For every arrangement of every ranked result in the meaning, some valid certificate gives a
permutation of the rows of the groups that HAVING keeps. Each group reads its certificate choices.
Proof sketch: project the sorted permutation of {name}`Query.exists_sorted_perm_of_meaningOn` onto
its output rows. Expand the grouped records in the permutation. -/
theorem groupedLists_of_meaning {context : EvalContext} {query window : Query}
    (aggregate : query.aggregate = true) (noFilter : query.filter = none)
    (noDistinct : query.distinct = none) (single : query.compound = none)
    (found : query.bindWindow context.parameters = some window) (offset : window.offset = 0)
    (limit : window.limit = none) {rows L : List ResultRow} {result : Bags.Ranked ResultRow}
    (permitted : query.meaningOn context (Bags.Bag.ofList rows) result)
    (arranged : result.arrange L) :
    ∃ certificate : BlockCertificate, certificate.Valid context query rows ∧
      L.Perm ((queryGroups context query rows).filterMap fun group =>
        if query.keepsGroup context group (certificate.group group) then
          some (query.groupRecord context group (certificate.group group)).1 else none) := by
  obtain ⟨certificate, valid, ordered, perm, -, rfl⟩ :=
    Query.exists_sorted_perm_of_meaningOn single found offset limit permitted arranged
  simp only [Query.uniqueRecords, single, noDistinct, records, aggregate,
    ite_true, filtered_of_filter_none _ noFilter] at perm
  refine ⟨certificate, valid, (perm.map Prod.fst).trans (.of_eq ?_)⟩
  rw [List.map_filterMap]
  congr 1
  funext group
  split <;> rfl

end Belay.Sqlite
