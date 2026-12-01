import Belay

set_option doc.verso true
set_option sql.check false
set_option maxRecDepth 8192

/-! Support of the A08 and A09 acceptance cases of ADR 0027 over the meaning of a query: the
choice of an aggregate call that a valid certificate gives ({lit}`Resolved.CallChoice.Valid`), the
arrangement of the rows that it reads, and the value of {lit}`min` with such a choice. -/

namespace SelectGroupCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database

/-- For every context, query, group, choices that are valid for the group
({name}`Resolved.GroupCertificate.Valid`), position of a result column and aggregate call of the
column: the choice of the column ({name}`Resolved.GroupCertificate.columnCall`) is valid for the
call over the group. Proof sketch: the default choice is valid; an entry of valid choices is valid
for the call of its column. -/
theorem columnCall_valid {context : Resolved.EvalContext} {query : Resolved.Query}
    {group : List (List Value)} {choice : Resolved.GroupCertificate}
    (valid : choice.Valid context query group) {index : Nat} {call : Resolved.Aggregate}
    (column : query.columns[index]? = some (.aggregate call)) :
    (choice.columnCall index).Valid context group call := by
  unfold Resolved.GroupCertificate.columnCall
  cases found : choice.columns.lookup index with
  | none => exact ⟨by simp, by simp⟩
  | some chosen =>
    obtain ⟨other, atIndex, chosenValid⟩ := valid.2.1 _ (Resolved.mem_of_lookup_eq_some found)
    rw [column] at atIndex
    cases atIndex
    exact chosenValid

/-- For every context, group, call and choice that is valid for the call over the group: the rows
that the choice reads ({name}`Resolved.CallChoice.arrange`) are a permutation of the group. Proof
sketch: an arrangement of a valid choice is a permutation; without one the rows are the group. -/
theorem arrange_perm {context : Resolved.EvalContext} {group : List (List Value)}
    {call : Resolved.Aggregate} {choice : Resolved.CallChoice}
    (valid : choice.Valid context group call) : (choice.arrange group).Perm group := by
  unfold Resolved.CallChoice.arrange
  cases found : choice.rows with
  | none => exact .refl _
  | some arranged => exact valid.1 arranged found

/-- For every context, group, call and choice that is valid for the call over the group: when the
call is no {lit}`min` or {lit}`max` whose operand is not NULL on some row of the group, the choice
has no member ({name}`Resolved.CallChoice.member`). Proof sketch: a valid member is the operand of
a row, and it is not NULL ({name}`Resolved.Aggregate.ExtremumMember`). -/
theorem member_none_of_nulls {context : Resolved.EvalContext} {group : List (List Value)}
    {call : Resolved.Aggregate} {choice : Resolved.CallChoice}
    (valid : choice.Valid context group call)
    (nulls : ∀ operand collation, (call = .min operand collation ∨ call = .max operand collation) →
      ∀ row ∈ group, (operand.eval context row).isNull = true) :
    choice.member = none := by
  cases found : choice.member with
  | none => rfl
  | some value =>
    obtain ⟨operand, collation, which, present, -, member⟩ := valid.2 value found
    obtain ⟨row, inGroup, rfl⟩ := List.mem_map.mp member
    rw [nulls operand collation which row inGroup] at present
    cases present

/-- For every context, rows, choice without a member and call: the call with the choice is the
call with the default choice over the rows that the choice reads. Proof sketch: by cases on the
call. -/
theorem eval_of_member_none {context : Resolved.EvalContext} {rows : List (List Value)}
    {choice : Resolved.CallChoice} (noMember : choice.member = none) (call : Resolved.Aggregate) :
    call.eval context rows choice = call.eval context (choice.arrange rows) {} := by
  cases call <;> simp [Resolved.Aggregate.eval, Resolved.CallChoice.pick, noMember]

/-- For every context, query, group, valid choices, position of a result column, aggregate call
of the column that is no {lit}`min` or {lit}`max` with an operand that is not NULL on some row:
some permutation {lit}`arranged` of the group gives the value of the column, the call with the
default choice over {lit}`arranged`. Proof sketch: {name}`columnCall_valid`,
{name}`member_none_of_nulls`, {name}`eval_of_member_none` and {name}`arrange_perm`. -/
theorem columnCall_eval_of_nulls {context : Resolved.EvalContext} {query : Resolved.Query}
    {group : List (List Value)} {choice : Resolved.GroupCertificate}
    (valid : choice.Valid context query group) {index : Nat} {call : Resolved.Aggregate}
    (column : query.columns[index]? = some (.aggregate call))
    (nulls : ∀ operand collation, (call = .min operand collation ∨ call = .max operand collation) →
      ∀ row ∈ group, (operand.eval context row).isNull = true) :
    ∃ arranged : List (List Value), arranged.Perm group ∧
      call.eval context group (choice.columnCall index) = call.eval context arranged {} :=
  have callValid := columnCall_valid valid column
  ⟨_, arrange_perm callValid, eval_of_member_none (member_none_of_nulls callValid nulls) call⟩

/-- Minimum rule with a choice: for every context, group, operand, collation and choice that is
valid for {lit}`min` of the operand over the group, the value {lit}`least` of the call with the
choice:
- is NULL exactly when the operand is NULL on every row;
- when it is not NULL, is the operand of a row, and it is at most the operand of every row where
  the operand is not NULL, under the collation.

Proof sketch: without a member the value is the extremum of a permutation of the operands
({name}`Resolved.extremum_spec`); a member compares equal to the extremum of the group, and the
comparison is transitive. -/
theorem min_of_valid {context : Resolved.EvalContext} {group : List (List Value)}
    {operand : Resolved.Expr} {collation : Collation} {choice : Resolved.CallChoice}
    (valid : choice.Valid context group (.min operand collation)) :
    (((Resolved.Aggregate.min operand collation).eval context group choice).isNull = true ↔
      ∀ value ∈ group.map (operand.eval context), value.isNull = true) ∧
    (((Resolved.Aggregate.min operand collation).eval context group choice).isNull = false →
      (Resolved.Aggregate.min operand collation).eval context group choice ∈
        group.map (operand.eval context) ∧
      ∀ value ∈ group.map (operand.eval context), value.isNull = false →
        (collation.compare ((Resolved.Aggregate.min operand collation).eval context group choice)
          value).isLE) := by
  cases found : choice.member with
  | none =>
    have perm := (arrange_perm valid).map (operand.eval context)
    rw [eval_of_member_none found]
    obtain ⟨nullIff, spec⟩ := Resolved.extremum_spec (cmp := collation.compare)
      ((choice.arrange group).map (operand.eval context))
    refine ⟨nullIff.trans ⟨fun all value member => all value (perm.mem_iff.mpr member),
      fun all value member => all value (perm.mem_iff.mp member)⟩, fun present => ?_⟩
    obtain ⟨member, least⟩ := spec present
    exact ⟨perm.mem_iff.mp member, fun value inGroup => least value (perm.mem_iff.mpr inGroup)⟩
  | some value =>
    obtain ⟨other, otherCollation, which, present, same, member⟩ := valid.2 value found
    rcases which with which | which <;> cases which
    have picked : (Resolved.Aggregate.min operand collation).eval context group choice = value := by
      simp [Resolved.Aggregate.eval, Resolved.CallChoice.pick, found]
    rw [picked]
    obtain ⟨nullIff, spec⟩ := Resolved.extremum_spec (cmp := collation.compare)
      (group.map (operand.eval context))
    have extremum : (Resolved.extremum (fun a b => collation.compare a b == .lt)
        (group.map (operand.eval context))).isNull = false := by
      cases isNull : (Resolved.extremum (fun a b => collation.compare a b == .lt)
        (group.map (operand.eval context))).isNull
      · rfl
      · rw [nullIff.mp isNull value member] at present
        cases present
    refine ⟨⟨fun isNull => ?_, fun all => ?_⟩, fun _ => ⟨member, fun other inGroup notNull => ?_⟩⟩
    · rw [present] at isNull
      cases isNull
    · rw [all value member] at present
      cases present
    have equal : (collation.compare value
        (Resolved.extremum (fun a b => collation.compare a b == .lt)
          (group.map (operand.eval context)))).isLE := by
      rw [show (Resolved.extremum (fun a b => collation.compare a b == .lt)
        (group.map (operand.eval context))) = (Resolved.Aggregate.min operand collation).eval
          context group from rfl, same]
      rfl
    exact Std.TransCmp.isLE_trans equal ((spec extremum).2 other inGroup notNull)

#print axioms columnCall_valid
#print axioms columnCall_eval_of_nulls
#print axioms min_of_valid

end SelectGroupCases
