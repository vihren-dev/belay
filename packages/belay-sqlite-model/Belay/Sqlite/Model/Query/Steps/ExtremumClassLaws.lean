module

import all Belay.Sqlite.Model.Query.Eval.AggregateValueLaws
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Steps.ExtremumMembershipLaws
public import Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Query.Steps.ExtremumMembershipLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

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
