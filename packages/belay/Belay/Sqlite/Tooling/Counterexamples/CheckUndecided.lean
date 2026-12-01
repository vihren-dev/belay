import Belay.Sqlite.Tooling.Counterexamples.CheckScreen
import Belay.Sqlite.Tooling.Counterexamples.ReplayDatabaseSql

set_option doc.verso true

/-! The databases that the compiled tests of a claim cannot decide. A query whose result the model
permits in more than one way gives an output {name}`Belay.Sqlite.Model.Output.permitted`, and the
compiled tests of programs can be undecided at such an output
({name}`Belay.Sqlite.Check.TestOutcome.undecided`). The search does not certify a database at
which the claim is undecided, and records why. -/

namespace Belay.Sqlite.Check

open Lean Meta Elab Term

/-- The two flags of a screen: whether the outcome fails, and whether it is undecided. -/
def TestOutcome.flags (outcome : TestOutcome) : Bool × Bool :=
  (outcome == .fails, outcome == .undecided)

/-- The compiled screens of a claim, from one compilation of its outcome ({name}`screenTerm`):
for a database and a value, the flags of the outcome ({name}`TestOutcome.flags`). The first flag
is true when the outcome fails: the database satisfies the premises of the claim and falsifies
its conclusion. The second flag is true when the outcome is undecided: the tests cannot decide a
premise or the conclusion there, because a run reaches a permitted output, and no premise fails.
It throws when the claim has no screen. -/
def compileScreens (proposition environment : Expr) (named : Array (Name × Expr)) :
    TermElabM (Database → Value → Bool × Bool) := do
  let outcome ← screenTerm proposition environment named
  let database := Lean.mkConst ``Database
  let value := Lean.mkConst ``Value
  let term ← withLocalDeclD `database database fun row => withLocalDeclD `value value fun cell =>
    do mkLambdaFVars #[row, cell] (mkApp (Lean.mkConst ``TestOutcome.flags)
      (mkApp2 outcome row cell).headBeta)
  checkCompiledClosure term
  let pair ← mkAppM ``Prod #[Lean.mkConst ``Bool, Lean.mkConst ``Bool]
  let type ← mkArrow database (← mkArrow value pair)
  compileTerm (Database → Value → Bool × Bool) type term

/-- The reason of a search that met a database it cannot decide: what failed, the database as SQL
when it has a SQL spelling, and what the user can do next. -/
def undecidedReason (database : Database) : String :=
  let shown := match Replay.databaseSql database with
    | some "" => " on the empty database"
    | some text => s!" on the database `{text}`"
    | none => ""
  s!"the check cannot decide the claim{shown}: a run of the claim reaches a query step whose \
    permitted results the check cannot list, for example group_concat over rows in any order, \
    and the search decides only queries that list their results. Prove the claim with \
    sql_run or sql_select, or supply a counterexample with (db := ...)"

end Belay.Sqlite.Check
