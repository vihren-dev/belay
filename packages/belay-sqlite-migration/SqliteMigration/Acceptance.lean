import SqliteMigration.Controls
import BelaySqlite

set_option doc.verso true

/-! Compare the built-in transaction handler against the public single-connection
reference. Neither client theorem assumes agreement of either evaluator. -/

namespace SqliteMigration

open Belay.Core Belay.Sqlite.Interaction Belay.Sqlite.Model
open BelaySqlite (Session Public)
open BelayFoundations.Exec (World)

variable (profile : Profile) (u : World Public)

/-- Use the standalone statement semantics in one fixed public world.
The client can ask for more statements after an error. -/
def builtIn : Admission := fun s q o => BelaySqlite.admits profile u s q o

/-- At every profile and public world, the built-in engine admits exactly
the published pair for every control. Proof sketch: specialize the three
control equations to the original syntax and empty binding list. -/
theorem builtIn_publishes : Control.Publishes (builtIn profile u) := by
  intro s q e h o
  cases h with
  | begin m => exact BelaySqlite.admits_begin profile u s m o
  | commit => exact BelaySqlite.admits_commit profile u s o
  | rollback => exact BelaySqlite.admits_rollback profile u s o

variable {A : Type} {p : Program Command A}

/-- For every execution profile, public world and initial reference state,
every finite adaptive transaction control client has the same observations
on both engines. These include the full interaction trace and final session.
Proof sketch: apply {name}`Control.clients` to {name}`builtIn_publishes`. -/
theorem transaction_clients (ok : InScope Control.scope p) (s : State)
    (o : Run Session Event Unit A) :
    (∃ r, Executes (specification { profile, mode := .execution }) p s r ∧ project r = o) ↔
      Observes (builtIn profile u) p (view s) o :=
  Control.clients _ _ (builtIn_publishes profile u) ok s o

/-- At every profile, public world and initial state, the replacement admits
exactly the projected reference sample for each finite adaptive control client.
Proof sketch: apply {name}`Control.sample` to the same publication equations. -/
theorem transaction_sample (ok : InScope Control.scope p) (s : State)
    (o : Run Session Event Unit A) :
    Observes (builtIn profile u) p (view s) o ↔
      o = project (run { profile, mode := .execution } p s) :=
  Control.sample _ _ (builtIn_publishes profile u) ok s o

end SqliteMigration
