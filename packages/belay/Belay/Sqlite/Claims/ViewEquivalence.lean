import Belay.Sqlite.Claims.Views
import Belay.Sqlite.Claims.ExecutionObservations

set_option doc.verso true

namespace Belay.Sqlite

/-- At one shared context, the views give equal actual return values and traces,
and exactly the same set of branch return values and traces. Final connections
are omitted. Errors and unmodeled stops remain visible through each view. Use
this weak comparison for observations that need not determine later execution. -/
def Sql.View.ObservationEquivAt {α : Type} {first second : Sql α}
    (left : View first) (right : View second) (state : ExecutionContext) : Prop :=
  observationProfile (first.runFrom state.clock state.index state.connection)
    (first.Branch state.clock state.index state.connection) (left.observation) =
  observationProfile (second.runFrom state.clock state.index state.connection)
    (second.Branch state.clock state.index state.connection) (right.observation)

/-- At one shared context, the views give equal actual full observations and
exactly the same set of branch full observations. Each observation retains the
optional value, projected trace, full connection, clock and raw next index.
Only the annotated successful outputs can be hidden; ordinary strong equivalence
still observes them. Use this relation when later SQL can inspect reached state. -/
def Sql.View.EquivAt {α : Type} {first second : Sql α}
    (left : View first) (right : View second) (state : ExecutionContext) : Prop :=
  observationProfile (first.runFrom state.clock state.index state.connection)
    (first.Branch state.clock state.index state.connection) (left.fullObservation state) =
  observationProfile (second.runFrom state.clock state.index state.connection)
    (second.Branch state.clock state.index state.connection) (right.fullObservation state)

/-- Weak projected comparison at every context satisfying the supplied predicate.
Contexts outside that domain require nothing; an empty domain is vacuous. -/
def Sql.View.ObservationEquivOn {α : Type} {first second : Sql α}
    (pre : ExecutionContext → Prop) (left : View first) (right : View second) : Prop :=
  ∀ state, pre state → left.ObservationEquivAt right state

/-- Full projected comparison at every context satisfying the supplied predicate.
The domain is explicit; composition must establish it at the relevant reached
contexts rather than resetting a connection or substituting a fresh environment. -/
def Sql.View.EquivOn {α : Type} {first second : Sql α}
    (pre : ExecutionContext → Prop) (left : View first) (right : View second) : Prop :=
  ∀ state, pre state → left.EquivAt right state

/-- Weak projected comparison at every shared context, without a domain restriction.
This relation alone does not justify replacing a prefix before arbitrary SQL. -/
def Sql.View.ObservationEquiv {α : Type} {first second : Sql α}
    (left : View first) (right : View second) : Prop := ∀ state, left.ObservationEquivAt right state

/-- Full projected comparison at every shared context. The exact descriptors are
part of the relation; a continuation comparison must account for those descriptors. -/
def Sql.View.Equiv {α : Type} {first second : Sql α}
    (left : View first) (right : View second) : Prop := ∀ state, left.EquivAt right state

/-- Equal full observations at a shared starting context imply equal weak observations.
The shared prior trace cancels; return values stay equal. Proof sketch: project the
value and trace fields, then cancel the common trace prefix. -/
theorem Sql.View.observation_eq_of_full {α : Type} {first second : Sql α}
    (left : View first) (right : View second) (state : ExecutionContext)
    (one two : SqlRun α) (same : left.fullObservation state one = right.fullObservation state two) :
    left.observation one = right.observation two := by
  have value := congrArg Prod.fst same
  have outputs := congrArg (fun result => result.2.outputs) same
  have trace : left.project one.outputs = right.project two.outputs := List.append_cancel_left outputs
  exact Prod.ext value trace

/-- Full projected comparison implies weak comparison at the same context, for both
actual execution and every branch observation. Proof sketch: match a full observation
on the other side, then discard its non-trace context and common prior trace. -/
theorem Sql.View.EquivAt.observation {α : Type} {first second : Sql α}
    {left : View first} {right : View second} {state : ExecutionContext}
    (same : left.EquivAt right state) : left.ObservationEquivAt right state := by
  exact observationProfile_transport same (Sql.Branch.actual first _ _ _)
    (Sql.Branch.actual second _ _ _) (fun one two _ _ equal =>
      left.observation_eq_of_full right state one two equal)

end Belay.Sqlite
