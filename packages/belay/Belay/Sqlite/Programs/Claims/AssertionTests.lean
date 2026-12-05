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

open Std.Do

/-- Test the proposition inside a pure assertion, including the postcondition of {name}`andOk`. -/
instance SufficientTest.pureAssertion (p : Prop) [test : SufficientTest p] :
    SufficientTest (SPred.pure p : SPred []).down := test

/-- A pure assertion ignores its state. Test the embedded proposition at any supplied state. -/
instance SufficientTest.pureAt {σ : Type u} (p : Prop) [test : SufficientTest p] (s : σ) :
    SufficientTest ((SPred.pure p : SPred [σ]) s).down := test

end Belay.Sqlite.Check
