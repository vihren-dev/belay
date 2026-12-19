module

public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Steps.BlockCertainty
import Belay.Sqlite.Model.Bags.BagLaws
import all Belay.Sqlite.Model.Query.Eval.AggregateEvaluationLaws
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty

public section

set_option doc.verso true

/-! The permitted representations of a minimum or maximum under a collation. -/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

/-- Whether {lit}`value` is a member of the extremum class of {lit}`values` under {lit}`cmp`:
NULL when each value is NULL (also for no value), else a value of the list that is a least value
({name}`isLeastOf`). -/
def inExtremumClass (cmp : Value → Value → Ordering) (values : List Value) (value : Value) :
    Bool :=
  (value == .null && values.all (·.isNull)) || (values.contains value && isLeastOf cmp values value)

/-- The extremum class of a bag of values under {lit}`cmp`, the meaning of {lit}`min` (with the
comparison of the collation) and of {lit}`max` (with the opposite comparison). A value
{lit}`value` is permitted when one of these holds:
- {lit}`value` is NULL and each value of the bag is NULL;
- {lit}`value` is in the bag, it is not NULL, and each value {lit}`other` of the bag is NULL or
  {lit}`cmp value other` is {lean}`Ordering.lt` or {lean}`Ordering.eq`. -/
def extremumClass (cmp : Value → Value → Ordering) (values : Bag Value) : ND Value := fun value =>
  (value = .null ∧ ∀ other ∈ values, other.isNull = true) ∨
    (value ∈ values ∧ value.isNull = false ∧
      ∀ other ∈ values, other.isNull = true ∨ (cmp value other).isLE = true)

/-- For each comparison, list and value: the decision {name}`inExtremumClass` is true exactly when
the extremum class of the bag of the list ({name}`extremumClass`) permits the value. Proof
sketch: unfold the Boolean test, and turn list membership, {lit}`List.all` and the Boolean
connectives into propositions; this gives the two cases of {name}`extremumClass`. -/
theorem inExtremumClass_iff (cmp : Value → Value → Ordering) (values : List Value)
    (value : Value) :
    inExtremumClass cmp values value = true ↔ extremumClass cmp (Bag.ofList values) value := by
  simp only [inExtremumClass, isLeastOf, extremumClass, Bag.mem_ofList, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem, Bool.not_eq_true']

/-- For each comparison, two lists that are permutations of each other and each value: the value
is in the extremum class of the first list exactly when it is in the class of the second. Proof
sketch: both are the class of one bag ({name}`inExtremumClass_iff`). -/
theorem inExtremumClass_perm (cmp : Value → Value → Ordering) {first second : List Value}
    (p : first.Perm second) (value : Value) :
    inExtremumClass cmp first value = inExtremumClass cmp second value :=
  Bool.eq_iff_iff.mpr (by rw [inExtremumClass_iff, inExtremumClass_iff, Bag.ofList_eq_iff.mpr p])

/-- For each comparison that is oriented and transitive and each list: the {name}`extremum` of
the list under the test {lit}`cmp a b == .lt` is in the extremum class of the list. Proof sketch:
when the extremum is NULL, each value is NULL; else it is a value of the list at or before each
value that is not NULL ({name}`extremum_spec`). -/
theorem extremum_inExtremumClass (cmp : Value → Value → Ordering) [Std.TransCmp cmp]
    (values : List Value) :
    inExtremumClass cmp values (extremum (fun a b => cmp a b == .lt) values) = true := by
  have spec := extremum_spec (cmp := cmp) values
  rw [inExtremumClass_iff]
  cases h : (extremum (fun a b => cmp a b == .lt) values).isNull
  · obtain ⟨m, least⟩ := spec.2 h
    refine .inr ⟨m, h, fun other o => ?_⟩
    cases n : other.isNull
    · exact .inr (least other o n)
    · exact .inl rfl
  · exact .inl ⟨Value.eq_null_of_isNull h, spec.1.mp h⟩

/-- For each comparison that is oriented and transitive, list on which {name}`extremumCertain` is
true and member of the extremum class of the list: the member is the {name}`extremum`. Proof
sketch: a NULL member means that each value is NULL, so the extremum is NULL
({name}`extremum_spec`); another member is a least value of the list, and the test names it. -/
theorem eq_extremum_of_certain (cmp : Value → Value → Ordering) [Std.TransCmp cmp]
    {values : List Value} (certain : extremumCertain cmp values = true) {value : Value}
    (member : inExtremumClass cmp values value = true) :
    value = extremum (fun a b => cmp a b == .lt) values := by
  simp only [inExtremumClass, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem] at member
  rcases member with ⟨rfl, nulls⟩ | ⟨m, least⟩
  · exact (Value.eq_null_of_isNull ((extremum_spec (cmp := cmp) values).1.mpr nulls)).symm
  · have := List.all_eq_true.mp certain value m
    simp only [least, Bool.not_true, Bool.false_or, beq_iff_eq] at this
    exact this

/-!
# The extremum class compared with the extremum

The class of {name}`inExtremumClass` is stated with the least values of a list, so that it is the
same for each arrangement of the list. Under an oriented, transitive comparison it is the class
that the record of the meaning names: the values that are not NULL and that compare equal to the
{name}`extremum`, or NULL when each value is NULL. So the extremum of each arrangement is a member,
and a member does not depend on the arrangement that gave the extremum.
-/

open Belay.Sqlite.Model.Bags

/-- For each comparison that is oriented and transitive and all values {lit}`a` and {lit}`b`: if
{lit}`cmp a b` and {lit}`cmp b a` are each {lean}`Ordering.lt` or {lean}`Ordering.eq`, then
{lit}`cmp a b` is {lean}`Ordering.eq`. Proof sketch: orientation turns {lit}`cmp b a` into the
swap of {lit}`cmp a b`, so the two premises exclude {lean}`Ordering.lt` and
{lean}`Ordering.gt`. -/
theorem compare_eq_of_isLE_both {cmp : Value → Value → Ordering} [Std.TransCmp cmp]
    {a b : Value} (ab : (cmp a b).isLE = true) (ba : (cmp b a).isLE = true) : cmp a b = .eq := by
  rw [Std.OrientedCmp.eq_swap (cmp := cmp) (a := b) (b := a)] at ba
  cases h : cmp a b <;> simp_all [Ordering.swap]

/-- For each comparison that is oriented and transitive, list {lit}`values` and value {lit}`value`:
the value is in the extremum class of the list ({name}`inExtremumClass`) if and only if one of these
holds:
- {lit}`value` is NULL and each value of the list is NULL;
- {lit}`value` is in the list, it is not NULL, and {lit}`cmp` compares it equal to the
  {name}`extremum` of the list under the test {lit}`cmp a b == .lt`.

Proof sketch: when {lit}`value` is in the list and not NULL, the extremum is not NULL and is at or
before each value that is not NULL ({name}`extremum_spec`). A least value and the extremum are
each at or before the other, so they compare equal; a value equal to the extremum is at or before
each value by transitivity. -/
theorem inExtremumClass_iff_compare (cmp : Value → Value → Ordering) [Std.TransCmp cmp]
    (values : List Value) (value : Value) :
    inExtremumClass cmp values value = true ↔
      (value = .null ∧ ∀ other ∈ values, other.isNull = true) ∨
        (value ∈ values ∧ value.isNull = false ∧
          cmp value (extremum (fun a b => cmp a b == .lt) values) = .eq) := by
  have spec := extremum_spec (cmp := cmp) values
  rw [inExtremumClass_iff]
  simp only [extremumClass, Bag.mem_ofList]
  refine or_congr Iff.rfl ⟨fun ⟨m, n, least⟩ => ⟨m, n, ?_⟩, fun ⟨m, n, e⟩ => ⟨m, n, ?_⟩⟩
  all_goals
    have notNull : (extremum (fun a b => cmp a b == .lt) values).isNull = false := by
      cases h : (extremum (fun a b => cmp a b == .lt) values).isNull
      · rfl
      · simp [spec.1.mp h value m] at n
    obtain ⟨em, eleast⟩ := spec.2 notNull
  · refine compare_eq_of_isLE_both ?_ (eleast value m n)
    exact (least _ em).resolve_left (by simp [notNull])
  · intro other o
    cases h : other.isNull
    · exact .inr (Std.TransCmp.isLE_trans (by simp [e]) (eleast other o h))
    · exact .inl rfl

/-- For each comparison that is oriented and transitive and two lists of which the first is a
permutation of the second: the {name}`extremum` of the first list is in the extremum class of the
second. So the extremum of each arrangement of a group is a valid member. Proof sketch:
{name}`extremum_inExtremumClass` and {name}`inExtremumClass_perm`. -/
theorem extremum_perm_inExtremumClass (cmp : Value → Value → Ordering) [Std.TransCmp cmp]
    {arranged values : List Value} (p : arranged.Perm values) :
    inExtremumClass cmp values (extremum (fun a b => cmp a b == .lt) arranged) = true :=
  (inExtremumClass_perm cmp p _) ▸ extremum_inExtremumClass cmp arranged

end Belay.Sqlite.Model.Resolved
