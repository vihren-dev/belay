import Belay.Sqlite.Program.Monad

set_option doc.verso true

/-! Run a program that can use private tables, including across calls.
The connection carries both images and one transaction boundary. -/

namespace Belay.Sqlite

/-- An execution of a program on a connection with MAIN and TEMP.
Use the returned connection for the next call. -/
structure SessionRun (α : Type) extends Model.SchemaRun where
  /-- The program result, absent if a model restriction ended the run. -/
  value : Option α

/-- Send statements on the same connection. For example, a program can
inspect a row from MAIN and then save a value in a private table.
The optional index counts previous statements for a caller-supplied clock. -/
def Sql.runSession {α : Type} (program : Sql α) (connection : SchemaConnection)
    (clock : Option Clock := none) (index : Nat := 0) : SessionRun α :=
  match program with
  | .pure value => { outputs := [], connection, value := some value }
  | .exec statement parameters rest =>
    match connection.step runContext clock index statement parameters with
    | .error reason => { outputs := [.unmodeled reason], connection, value := none }
    | .ok [] => { outputs := [.unmodeled Model.unmodeledHere], connection, value := none }
    | .ok (first :: _) =>
      let later := (rest first.output).runSession first.next clock (index + 1)
      { later with outputs := first.output :: later.outputs }

/-- Every visible and saved database of a connection is valid under
the pinned profile. For example, this holds for a fresh pair of databases. -/
abbrev SessionValid (connection : SchemaConnection) : Prop :=
  Model.SchemaConnection.Holds (Model.Database.Valid Profile.pinned) connection

/-- An explicit pair starts a valid session. Proof sketch: each visible
image supplies its own proof, and no transaction is open. -/
theorem Database.withTemp_valid (main temp : Database) (counters : Counters) :
    SessionValid (main.withTemp temp counters) := by
  constructor
  · intro slot image member
    cases slot with
    | main => simp [withTemp] at member; subst image; exact main.valid
    | temp => simp [withTemp] at member; subst image; exact temp.valid
    | attached i => cases member
  · intro saved found
    cases found

/-- A program preserves validity for any choice of its continuation.
Proof sketch: induct on the program. A restriction keeps the connection.
The first admitted execution preserves both schemas by
{name}`Model.SchemaConnection.step_valid`, so the induction hypothesis
applies to the continuation chosen by its output. -/
theorem Sql.runSession_valid {α : Type} (program : Sql α) (clock : Option Clock) :
    ∀ index connection, SessionValid connection →
      SessionValid (program.runSession connection clock index).connection := by
  induction program with
  | pure value => exact fun _ _ valid => valid
  | exec statement params rest ih =>
    intro index connection valid
    unfold runSession
    cases found : connection.step runContext clock index statement params with
    | error _ => exact valid
    | ok results =>
      cases results with
      | nil => exact valid
      | cons first tail =>
        exact ih first.output _ _ (Model.SchemaConnection.step_valid rfl valid found first List.mem_cons_self)

/-- The visible MAIN image, including changes in an open transaction. -/
def SessionRun.visibleMain {α : Type} (run : SessionRun α) : Database.Raw :=
  run.connection.state.database.main

/-- The private image for the connection that executed the program. -/
def SessionRun.visibleTemp {α : Type} (run : SessionRun α) : Database.Raw :=
  run.connection.state.database.temp

/-- The MAIN image visible to a new reader outside this transaction. -/
def SessionRun.committedMain {α : Type} (run : SessionRun α) : Database.Raw :=
  (run.connection.state.snapshot.getD run.connection.state.database).main

end Belay.Sqlite
