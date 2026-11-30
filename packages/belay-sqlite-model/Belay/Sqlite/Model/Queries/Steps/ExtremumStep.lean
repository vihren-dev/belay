import Belay.Sqlite.Model.Queries.Evaluation.AggregateValueRules
import Belay.Sqlite.Model.Certificates.Certainty

set_option doc.verso true


namespace Belay.Sqlite.Model.Resolved

/-!
# The extremum class of MIN and MAX

{lit}`min` and {lit}`max` give a value of their operand that is not NULL and that no other value
improves on, under a comparison. Values that compare equal can differ, for example {lit}`'a'` and
{lit}`'A'` under {lit}`NOCASE`, or {lit}`1` and {lit}`1.0`. SQLite does not say which one it gives,
so the step gives the class of these values, and the choice is one member of the class (the
member, not an arrangement). Without a value that is not NULL, the class has only NULL. The
default member is the value of {name}`extremum`: the first least value in list order, as
{name}`Aggregate.eval` gives it. The comparison is an argument; {lit}`max` uses the opposite
comparison.
-/

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- Whether {lit}`value` is a least value of {lit}`values` under {lit}`cmp`: it is not NULL, and
{lit}`cmp` puts it at or before each value of {lit}`values` that is not NULL. -/
def isLeastOf (cmp : Value → Value → Ordering) (values : List Value) (value : Value) : Bool :=
  !value.isNull && values.all fun other => other.isNull || (cmp value other).isLE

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

/-- The step of the extremum class: its input is the list of the operand values, its choice and
its run are the member, and its meaning is {name}`extremumClass` of the bag of the values. A
member is valid when it is in the class ({name}`inExtremumClass`). The default member is the
{name}`extremum` of the values, the value of {lit}`min` today. -/
def extremumStep (cmp : Value → Value → Ordering) :
    Step (List Value) Value Value (Bag Value) Value where
  form := Bag.ofList
  shown := id
  meaning := extremumClass cmp
  valid := inExtremumClass cmp
  default := extremum fun a b => cmp a b == .lt
  stepWith _ value := value

/-- For each comparison that is oriented and transitive: the step of the extremum class is
lawful. For each list of values, the class of its bag permits exactly the members that are valid,
and the default member is valid. Proof sketch: the run of a member is the member, so the law is
{name}`inExtremumClass_iff`; the default is {name}`extremum_inExtremumClass`. -/
theorem extremumStep_lawful (cmp : Value → Value → Ordering) [Std.TransCmp cmp] :
    (extremumStep cmp).Lawful where
  meaning_iff values out := by
    show extremumClass cmp (Bag.ofList values) out ↔
      ∃ c, inExtremumClass cmp values c = true ∧ out = c
    rw [← inExtremumClass_iff]
    exact ⟨fun h => ⟨out, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ h⟩
  valid_default := extremum_inExtremumClass cmp

/-- Whether each least value of the list ({name}`isLeastOf`) is the {name}`extremum`. Under an
oriented, transitive comparison ({name}`Std.TransCmp`), the test is true exactly when the
extremum class has one member (the next theorem gives one direction); for another
comparison the class can be empty while the test is true. Two values that differ but compare
equal make the test false only when they are least values, such as {lit}`'a'` and {lit}`'A'`
under {lit}`NOCASE` as the minimum. -/
def extremumCertain (cmp : Value → Value → Ordering) (values : List Value) : Bool :=
  values.all fun value =>
    !isLeastOf cmp values value || value == extremum (fun a b => cmp a b == .lt) values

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

/-- The certainty test of the step of the extremum class: {name}`extremumCertain`. When it is
true, each valid member is the {name}`extremum`, so each valid choice shows the same value. -/
def CertaintyTest.extremumStep (cmp : Value → Value → Ordering) [Std.TransCmp cmp] :
    CertaintyTest (Resolved.extremumStep cmp) where
  test := extremumCertain cmp
  same_result _ ht _ _ v₁ v₂ :=
    (eq_extremum_of_certain cmp ht v₁).trans (eq_extremum_of_certain cmp ht v₂).symm

end Belay.Sqlite.Model.Resolved
