import Belay.Sqlite.Programs.Claims.QueryTests
import Belay.Sqlite.Programs.Claims.TwoStateAssertions

set_option doc.verso true

/-! The counterexample screen reads row assertions in one or two execution contexts.
These instances use the compiled result test at the observation that each assertion specifies. -/

namespace Belay.Sqlite.Check

open Belay.Sqlite Model

/-- Test row presence with the result test for a nonzero row count. -/
instance SufficientTest.hasRows (permits : Bags.Ranked (List Value) → Prop) (out : Output) :
    SufficientTest (out.hasRows permits = true) :=
  (Output.testResult permits (·.toBag.card ≠ 0) out).transfer
    (out.hasRows_iff_returnsResult permits).symm

/-- Test row absence with the result test for a zero row count. -/
instance SufficientTest.hasNoRows (permits : Bags.Ranked (List Value) → Prop) (out : Output) :
    SufficientTest (out.hasNoRows permits = true) :=
  (Output.testResult permits (·.toBag.card = 0) out).transfer
    (out.hasNoRows_iff_returnsResult permits).symm

/-- Test the observed output of the query in this context. A missing output fails. -/
instance SufficientTest.inContext (s : Script) (c : ExecutionContext) (q : s.isQuery = true) :
    SufficientTest (Holds.inContext s c q) := by
  unfold Holds.inContext
  cases s.outputIn c with
  | none => exact SufficientTest.ofDecidable (false = true)
  | some out => exact SufficientTest.hasRows _ out

/-- Test the query on the reached database with its default observation. -/
instance SufficientTest.reached (s : Script) (c : ExecutionContext) (q : s.isQuery = true) :
    SufficientTest (Holds.reached s c q) := inContext s c.defaultObservation q

/-- Test the output observed with the given initial database and execution context. -/
instance SufficientTest.inContextSince (s : Script) (d : Database) (c : ExecutionContext)
    (q : s.isQuery = true) : SufficientTest (Holds.inContextSince s d c q) := hasRows _ _

/-- Test the two-state query with the default observation of the reached database. -/
instance SufficientTest.reachedSince (s : Script) (d : Database) (c : ExecutionContext)
    (q : s.isQuery = true) : SufficientTest (Holds.reachedSince s d c q) :=
  inContextSince s d c.defaultObservation q

/-- Apply the reached-database test to the assertion {name}`holds`. -/
instance SufficientTest.holds (q : Script) (valid : q.isQuery = true) (c : ExecutionContext) :
    SufficientTest ((holds q valid c).down) := reached q c valid

/-- Apply the real-context test to the assertion {name}`holdsInContext`. -/
instance SufficientTest.holdsInContext (q : Script) (valid : q.isQuery = true)
    (c : ExecutionContext) : SufficientTest ((holdsInContext q valid c).down) := inContext q c valid

/-- Apply the two-state reached-database test to the assertion {name}`holdsSince`. -/
instance SufficientTest.holdsSince (q : Script) (d : Database) (valid : q.isQuery = true)
    (c : ExecutionContext) : SufficientTest ((holdsSince d q valid c).down) :=
  reachedSince q d c valid

/-- Apply the two-state real-context test to the assertion {name}`holdsInContextSince`. -/
instance SufficientTest.holdsInContextSince (q : Script) (d : Database) (valid : q.isQuery = true)
    (c : ExecutionContext) : SufficientTest ((holdsInContextSince d q valid c).down) :=
  inContextSince q d c valid

/-- Test the error-free trace and the postcondition of {name}`andOkWith`. -/
instance SufficientTest.andOkWith {α : Type} (post : α → ContextAssertion) (v : α)
    (c : ExecutionContext) [SufficientTest (post v c).down] :
    SufficientTest (((andOkWith post).1 v c).down) :=
  inferInstanceAs (SufficientTest (List.allOk c.outputs = true ∧ (post v c).down))

/-- Test the conditional postcondition of {name}`ifOkWith` at a returned value. -/
instance SufficientTest.ifOkWith {α : Type} (post : α → ContextAssertion) (v : α)
    (c : ExecutionContext) [SufficientTest (post v c).down] :
    SufficientTest (((ifOkWith post).1 v c).down) :=
  inferInstanceAs (SufficientTest (List.allOk c.outputs = true → (post v c).down))

/-- Test {name}`andOk` with the assertion at the reached context. -/
instance SufficientTest.andOk {α : Type} (post : ContextAssertion) (v : α)
    (c : ExecutionContext) [SufficientTest (post c).down] :
    SufficientTest (((andOk post).1 v c).down) :=
  SufficientTest.andOkWith (fun _ : α => post) v c

/-- Test {name}`ifOk` with the assertion at the reached context. -/
instance SufficientTest.ifOk {α : Type} (post : ContextAssertion) (v : α)
    (c : ExecutionContext) [SufficientTest (post c).down] :
    SufficientTest (((ifOk post).1 v c).down) :=
  SufficientTest.ifOkWith (fun _ : α => post) v c

end Belay.Sqlite.Check
