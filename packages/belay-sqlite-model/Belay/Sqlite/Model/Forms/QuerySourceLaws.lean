module

public import Belay.Sqlite.Model.Forms.QueryTests
import all Belay.Sqlite.Model.Forms.QueryTests

public section

set_option doc.verso true

/-! Characterize a first table source independently of query evaluation. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every position, {name}`QuerySource.first` gives an inner source for the table
at that position with no join condition.
Proof sketch: expand the constructor at the given table position. -/
theorem QuerySource.first_eq (position : Nat) :
    QuerySource.first position = { kind := .inner, source := .table position, condition := none } := by rfl

/-- For every compound, {name}`Compound.terms` lists the first operand followed by each
remaining operand in order. Proof sketch: unfold the projection of the operand indices. -/
theorem Compound.terms_eq (compound : Compound) :
    compound.terms = compound.first :: compound.rest.map (·.2) := by rfl

/-- Only a {lit}`json_each` source passes the test. Proof sketch: inspect each source constructor. -/
theorem Source.isEach_eq (source : Source) :
    source.isEach = match source with
      | .each .. => true
      | _ => false := by cases source <;> rfl

end Belay.Sqlite.Model.Resolved
