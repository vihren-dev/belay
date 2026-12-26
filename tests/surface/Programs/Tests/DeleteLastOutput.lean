import SelectContextCases

set_option doc.verso true
set_option sql.check false

namespace DeleteLastOutput
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open scoped Belay.Sqlite.LastOutput
open SelectContextCases (bigScript deleteScript)
open SelectJoinCases (shop)

/-- The equivalent read on the starting database. -/
def referenceScript : Script := sql r"SELECT customer_id, amount FROM orders WHERE customer_id IS NOT NULL AND amount > 5"

/-- For every shop database, deleting orders without a customer and then reading big
orders gives the same last output as filtering the initial orders. Proof sketch: the compiler
produces identical scan data, so the comparison closes directly. -/
theorem delete_last : deleteScript; bigScript ~ referenceScript on shop := by sql_run

/-- The compiler itself produces the same normalized plan on both sides. Proof sketch: reduce
the two successful compiler results and compare their data by reflexivity. -/
example : ((((deleteScript ++ bigScript).compileScan? shop).get (by rfl)).val) =
    ((referenceScript.compileScan? shop).get (by rfl)).val := rfl

#print axioms delete_last

/-- An overflowing ABS records an error before execution continues. -/
private def overflow := sql r"SELECT abs(-9223372036854775808)"

/-- A final query with a fixed output after the earlier error. -/
private def seven := sql r"SELECT 7"

example : (shop.run (send (overflow ++ seven))).outputs = [.error 1, Output.bag [[.integer 7]]] := by decide +kernel

-- Every execution ends with the reply to SELECT 7. Keep the connection after the
-- overflow abstract so the kernel need not unfold the first step inside the second.
set_option maxHeartbeats 300000 in
example : overflow; seven ~ seven on shop := by
  intro db schema env complete
  let initial := ExecutionContext.initial db env
  let stmt := overflow.statements[0].1
  let both := Sql.exec stmt [] (fun o => (send seven).map (o :: ·))
  have step : ∃ next, runScriptStep runContext initial.clock 0 initial.connection stmt [] =
      .continued (.error 1) next [] := ⟨_, by rfl⟩
  obtain ⟨next, step⟩ := step
  have one : both.hasOneBranch initial.clock 0 initial.connection = true := by
    unfold both
    rw [Sql.hasOneBranch, step]
    rfl
  have two : (send seven).hasOneBranch initial.clock 0 initial.connection = true := rfl
  apply observationProfile_of_singletons (actualLeft := both.runFrom initial.clock 0 initial.connection)
  · exact fun run => Sql.branch_iff_actual _ _ _ _ run one
  · exact fun run => Sql.branch_iff_actual _ _ _ _ run two
  · dsimp only [both]
    rw [Sql.runFrom, step]
    rfl

example : ¬ (seven; overflow ~ seven on shop) := by
  intro same
  let env : Env := { Env.newConnection with clock := some fun _ => 0 }
  have actual := Sql.profile_samples (s := ExecutionContext.initial shop env)
    (same shop rfl env ⟨rfl, rfl, rfl, rfl⟩) (by decide +kernel)
  change some (some (Reply.error 1)) = some (some (Reply.rows [[.integer 7]])) at actual
  cases actual

example : (referenceScript ~ deleteScript; bigScript on shop) := by
  intro db schema env complete
  exact (delete_last db schema env complete).symm

end DeleteLastOutput
