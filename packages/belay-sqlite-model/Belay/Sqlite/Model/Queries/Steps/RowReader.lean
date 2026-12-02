import Belay.Sqlite.Model.Certificates.Certainty
import Belay.Sqlite.Model.Queries.Steps.CallCertain
import Belay.Sqlite.Model.Bags.Bag

set_option doc.verso true

/-!
# A reader of one row of a group

A reader of the row of a group (P6) reads one row that it chooses from the rows of the group
(ADR 0035, D2): a result column, the {lit}`HAVING` condition or an {lit}`ORDER BY` term.
{lit}`readerStep fallback empty read` is this step. Its choice is an optional row, of type
{lit}`Option α` for rows of type {lit}`α`: a row of the group, or {lit}`none` for the row that
{lit}`fallback` gives, the row of the evaluator. Its meaning permits the value that {lit}`read`
gives on each row of the group, and on a group of no rows the value on the row {lit}`empty`.
{lit}`fixedStep value` is the step of a reader that is not in the query: it permits only
{lit}`value`, and only the choice without a row.
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

variable {α β : Type} [BEq α] [LawfulBEq α]

/-- The values that a reader permits on a bag of rows: the value of {lit}`read` on a row of the
bag, or on the row {lit}`empty` when the bag has no row. -/
def readerMeaning (empty : α) (read : α → β) (bag : Bag α) : ND β :=
  fun value => (∃ row ∈ bag, value = read row) ∨ ((∀ row, row ∉ bag) ∧ value = read empty)

/-- The step of a reader of one row: its input is the list of the rows of the group, its form is
{name}`Bag.ofList`, its meaning is {name}`readerMeaning`, a choice is valid when it is no row or
a row of the list, the default choice is no row, and its run reads the row of the choice, or
without one the row {lit}`fallback` of the list. -/
def readerStep (fallback : List α → α) (empty : α) (read : α → β) :
    Step (List α) (Option α) β (Bag α) β where
  form := Bag.ofList
  shown := id
  meaning := readerMeaning empty read
  valid rows choice := choice.all rows.contains
  default _ := none
  stepWith rows choice := read (choice.getD (fallback rows))

/-- The row {lit}`fallback rows` is a row of {lit}`rows`, or {lit}`rows` is empty and the row is
{lit}`empty`, for each list {lit}`rows`. -/
def FallbackInRows (fallback : List α → α) (empty : α) : Prop :=
  ∀ rows, fallback rows ∈ rows ∨ (rows = [] ∧ fallback rows = empty)

/-- For each function {lit}`fallback` and row {lit}`empty` that meet {name}`FallbackInRows`, and
each function {lit}`read`: the step of the reader is lawful. Other proofs use it for each reader
of a group. Proof sketch: a row of the group is a valid choice; the choice without a row reads
the fallback row, which is a row of the group or, on a group of no rows, the row
{lit}`empty`. -/
theorem readerStep_lawful {fallback : List α → α} {empty : α} (read : α → β)
    (inRows : FallbackInRows fallback empty) : (readerStep fallback empty read).Lawful := by
  refine ⟨fun rows value => ?_, fun _ => rfl⟩
  show (∃ row ∈ Bag.ofList rows, value = read row) ∨
      ((∀ row, row ∉ Bag.ofList rows) ∧ value = read empty) ↔
    ∃ choice : Option α, choice.all rows.contains = true ∧
      value = read (choice.getD (fallback rows))
  simp only [Bag.mem_ofList]
  constructor
  · rintro (⟨row, member, rfl⟩ | ⟨none, rfl⟩)
    · exact ⟨some row, by simpa [List.contains_iff_mem] using member, rfl⟩
    · refine ⟨.none, rfl, ?_⟩
      rcases inRows rows with member | ⟨_, e⟩
      · exact absurd member (none _)
      · simp [e]
  · rintro ⟨_ | row, valid, rfl⟩
    · rcases inRows rows with member | ⟨rfl, e⟩
      · exact .inl ⟨_, member, rfl⟩
      · exact .inr ⟨fun _ m => (nomatch m), by simp [e]⟩
    · exact .inl ⟨row, by simpa [List.contains_iff_mem] using valid, rfl⟩

/-- For each choice that is valid for the reader on {lit}`rows`: its run reads a row of
{lit}`rows`, or the fallback row.
Proof sketch: without a choice the reader reads the fallback row; a chosen row is a row of
{lit}`rows` by the check of the choice. -/
theorem readerStep_run_cases {fallback : List α → α} {empty : α} {read : α → β}
    {rows : List α} {choice : Option α}
    (valid : (readerStep fallback empty read).valid rows choice = true) :
    (readerStep fallback empty read).stepWith rows choice = read (fallback rows) ∨
      ∃ row ∈ rows, (readerStep fallback empty read).stepWith rows choice = read row := by
  cases choice with
  | none => exact .inl rfl
  | some row => exact .inr ⟨row, by simpa [readerStep] using valid, rfl⟩

/-- The certainty test of a reader: true when {lit}`read` gives the same value on each row of the
group as on the fallback row. Then each valid choice reads that value. -/
def CertaintyTest.readerStep [BEq β] [LawfulBEq β] (fallback : List α → α) (empty : α)
    (read : α → β) : CertaintyTest (Resolved.readerStep fallback empty read) where
  test := readerCertain fallback read
  same_result rows ht c₁ c₂ v₁ v₂ := by
    have same : ∀ c, (Resolved.readerStep fallback empty read).valid rows c = true →
        (Resolved.readerStep fallback empty read).stepWith rows c = read (fallback rows) := by
      intro c v
      rcases readerStep_run_cases v with e | ⟨row, member, e⟩
      · exact e
      · rw [e]
        simpa using List.all_eq_true.mp ht row member
    exact (same c₁ v₁).trans (same c₂ v₂).symm

/-- The step of a reader that the query does not have: its meaning permits only {lit}`value`, the
only valid choice is no row, and its run is {lit}`value`. -/
def fixedStep (value : β) : Step (List α) (Option α) β (Bag α) β where
  form := Bag.ofList
  shown := id
  meaning _ := pure value
  valid _ choice := choice.isNone
  default _ := none
  stepWith _ _ := value

omit [BEq α] [LawfulBEq α] in
/-- For each value: {name}`fixedStep` of the value is lawful. Proof sketch: the choice without a
row is valid and gives the value. -/
theorem fixedStep_lawful (value : β) : (fixedStep (α := α) value).Lawful :=
  ⟨fun _ _ => ⟨fun e => ⟨none, rfl, e⟩, fun ⟨_, _, e⟩ => e⟩, fun _ => rfl⟩

/-- The certainty test of {name}`fixedStep`: true on each input. -/
def CertaintyTest.fixedStep (value : β) : CertaintyTest (Resolved.fixedStep (α := α) value) where
  test _ := true
  same_result _ _ _ _ _ _ := rfl

end Belay.Sqlite.Model.Resolved
