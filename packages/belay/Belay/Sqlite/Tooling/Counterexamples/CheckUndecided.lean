import Belay.Sqlite.Tooling.Counterexamples.CheckScreen
import Belay.Sqlite.Tooling.Counterexamples.ReplayDatabaseSql

set_option doc.verso true

/-! The databases that the compiled tests of a claim cannot decide. A query whose result the model
permits in more than one way gives an output {name}`Belay.Sqlite.Model.Output.permitted`, and the
compiled tests of programs are false at such an output whether the claim holds or not. The search
does not certify such a database and records why. -/

namespace Belay.Sqlite.Check

open Lean Meta Elab Term

/-- The compiled screens of a claim, from one compilation: for a database and a value, the screen
of the claim ({name}`screenTerm`) and the screen of the databases at which the tests of the claim
cannot decide it ({name}`screenTerm` with {lit}`undecided`). A database of the second screen
satisfies the premises of the claim, and a run of its conclusion reaches a permitted output. The
second screen is false everywhere when it does not build. It throws when the claim has no
screen. -/
def compileScreens (proposition environment : Expr) (named : Array (Name × Expr)) :
    TermElabM (Database → Value → Bool × Bool) := do
  let refutes ← screenTerm proposition environment named
  let database := Lean.mkConst ``Database
  let value := Lean.mkConst ``Value
  let never := mkLambda `database .default database (mkLambda `value .default value
    (Lean.mkConst ``false))
  let undecided ← try screenTerm proposition environment named (undecided := true)
    catch _ => pure never
  let term ← withLocalDeclD `database database fun row => withLocalDeclD `value value fun cell =>
    do mkLambdaFVars #[row, cell] (← mkAppM ``Prod.mk
      #[(mkApp2 refutes row cell).headBeta, (mkApp2 undecided row cell).headBeta])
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
  s!"the check cannot decide the claim{shown}: a query of the claim has a result whose rows the \
    model permits in more than one order or value, for example group_concat over rows in any \
    order, and the search decides only queries that list their results. Prove the claim with \
    sql_run or sql_select, or supply a counterexample with (db := ...)"

end Belay.Sqlite.Check
