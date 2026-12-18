module

public import Belay.Sqlite.Model.Bags.Exec
public import Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputsLaws
import all Belay.Sqlite.Model.Execution.State.Output

public section

set_option doc.verso true

/-! The row lists an application can read, and equivalence of observations of two outputs. -/

namespace Belay.Sqlite.Model

/-- A list of rows can be read from an output in the following cases.

* For {name}`Output.rows`, the ranked result admits the list under {name}`Bags.Ranked.arrange`.
* For {name}`Output.oneOf`, at least one member admits the list. An empty choice admits no list.
* For {name}`Output.permitted`, the sample or a result allowed by the statement predicate
  admits the list.
* A completion, an error and an unmodeled output admit no list.

For example, both orders of two unordered rows are readable. -/
def Output.Permits (permits : Bags.Ranked (List Value) → Prop) :
    Output → List (List Value) → Prop
  | .rows result, list => result.arrange list
  | .oneOf results, list => ∃ result ∈ results, result.arrange list
  | .permitted sample, list => sample.arrange list ∨ ∃ result, permits result ∧ result.arrange list
  | .done _, _ | .error _, _ | .unmodeled _, _ => False

/-- Decide list membership for a listed result or choice. At a permitted output, membership
uses the classical decision for the supplied meaning. -/
noncomputable instance (permits : Bags.Ranked (List Value) → Prop)
    (output : Output) (list : List (List Value)) : Decidable (output.Permits permits list) :=
  match output with
  | .rows result => inferInstanceAs (Decidable (result.arrange list))
  | .oneOf results => inferInstanceAs (Decidable (∃ result ∈ results, result.arrange list))
  | .permitted _ => Classical.propDecidable _
  | .done _ | .error _ | .unmodeled _ => isFalse (by exact id)

/-- The non-query observation of an output. A completion, error, unmodeled output or empty
choice keeps its identity. Each other output gives none, so an application compares those
outputs by the row lists it can read. -/
private def Output.nonQueryObservation (output : Output) : Option Output :=
  match output with
  | .rows _ | .oneOf (_ :: _) | .permitted _ => none
  | .done _ | .error _ | .unmodeled _ | .oneOf [] => some output

/-- Two outputs are equivalent when both conditions hold.

* A completion, error, unmodeled output or empty choice on either side requires the identical
  output on the other side. Otherwise both outputs are query results.
* For every row list, the first output permits it under the first predicate exactly when the
  second permits it under the second predicate ({name}`Output.Permits`).

For example, an unordered pair is equivalent to a choice of its two orders. -/
def Output.Equivalent (left right : Bags.Ranked (List Value) → Prop)
    (first second : Output) : Prop :=
  first.nonQueryObservation = second.nonQueryObservation ∧
    ∀ list, first.Permits left list ↔ second.Permits right list

end Belay.Sqlite.Model
