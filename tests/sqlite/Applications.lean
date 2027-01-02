import ApplicationBranchKinds
import SqliteMigration.Host

set_option doc.verso true
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-! Run the original application fixture on the integrated statement host.
No SQL, application, database, or selection logic is reconstructed here. -/

namespace SqliteMigration.Applications
open Belay.Sqlite ApplicationBranchKindsFixture
open BelaySqlite (Session Public Ops replay world)
open BelaySqlite.Host
open BelayFoundations.Exec (World End)

variable {α : Type}

/-- Use the clock, position and connection of the unchanged surface fixture. -/
def original (ctx : ExecutionContext) : Interaction.State :=
  ⟨ctx.clock, ctx.index, ctx.connection⟩

/-- Use index zero at every reached decision for the documented sample. -/
def first : World Public := fun _ => 0
/-- Use the final index for the alternative witness. -/
def last : World Public := fun q => Fin.last q.last

/-- Use the same public program and original start with the integrated host. -/
def tree (p : Sql α) (ctx : ExecutionContext := start) :=
  program .pinned p (view (original ctx))

/-- Run the complete application once under the first decision schedule. -/
def sampled (p : Sql α) (ctx : ExecutionContext) := replay (world first first) (tree p ctx)

/-- The first replay has the same ordered interaction events and final answer and session, or the same attempted request at a stop, as the reference sample. -/
def matchesReference (p : Sql α) (ctx : ExecutionContext := start) : Prop :=
  (match sampled p ctx with
    | .gap _ => none
    | .value h => some (Host.visible h)) =
  some (project (Interaction.run { profile := .pinned, mode := .execution } p.program (original ctx)))

/-- Both samples agree on the default unordered pick and its selected continuation.
Proof by reduction of both host executions. -/
theorem compare_choose : matchesReference (chooser.interp interface) := by unfold matchesReference; rfl'

/-- Both samples agree on the duplicate error and its successful continuation.
Proof by reduction of both host executions. -/
theorem compare_error : matchesReference (afterError.interp interface) := by unfold matchesReference; rfl'

/-- Both samples agree on the attempted clock read with no clock.
Proof by reduction of both host executions. -/
theorem compare_stop : matchesReference (afterClock.interp interface) startUndated := by unfold matchesReference; rfl'

/-- Both samples agree on the timestamp and following read with a clock.
Proof by reduction of both host executions. -/
theorem compare_clock : matchesReference (afterClock.interp interface) := by unfold matchesReference; rfl'

/-- Both samples agree on the opened transaction and its saved image.
Proof by reduction of both host executions. -/
theorem compare_begin : matchesReference opens := by unfold matchesReference; rfl'

/-- Both samples agree on the empty deletion and its idle successor.
Proof by reduction of both host executions. -/
theorem compare_delete : matchesReference keeps := by unfold matchesReference; rfl'

/-- For a replay, keep just the replies and the returned number, if both
the model and the application finished. -/
def answer : End (History Nat) → Option (List Reply × Nat)
  | .gap _ => none
  | .value h => h.completed.map fun pair => (h.replies, pair.1)

/-- The three numeric statements in the fixture cannot be interchanged.
Only the two continuations that follow their own input are valid. -/
def low : List Reply × Nat := ([.rows [[1]], .rows [[100]]], 100)

/-- The result after the second row, with the reply that chose it. -/
def high : List Reply × Nat := ([.rows [[2]], .rows [[200]]], 200)

/-- The default chooser returns 100 after the first row. Proof by
reduction of the whole application, including its second request. -/
theorem chooser_sample : answer (sampled (chooser.interp interface) start) = some low := by rfl'

/-- In the same public world the low path is permitted. Proof sketch:
the default replay witnesses this path. -/
theorem chooser_low :
    ∃ e, BelaySqlite.allowed (tree (chooser.interp interface)) first e ∧ answer e = some low :=
  ⟨_, BelaySqlite.replay_allowed first first _, chooser_sample⟩

/-- The second row can select the high path in the same public world.
Proof sketch: take the last hidden answer and reduce the application. -/
theorem chooser_high :
    ∃ e, BelaySqlite.allowed (tree (chooser.interp interface)) first e ∧ answer e = some high :=
  ⟨_, BelaySqlite.replay_allowed first last _, by rfl'⟩

/-- A fixture with no further questions has a single end independently
of every decision. Reject a gap outside the recorded history. -/
def settled : BelayFoundations.Exec.Program Ops (History α) → Bool
  | .ret _ => true
  | .gap _ | .ask .. => false

/-- Recognize a single binary hidden decision with two terminal histories. -/
def binary : BelayFoundations.Exec.Program Ops (History α) → Bool
  | .ask (.choose d) k => decide (d.last = 1 ∧ settled (k 0) = true ∧ settled (k (Fin.last d.last)) = true)
  | .ret _ | .gap _ | .ask (.read _) _ => false

/-- For every tree that returns a history directly, the only allowed end
equals its replay, whatever the public or private decisions. Proof by cases. -/
private theorem immediate (p : BelayFoundations.Exec.Program Ops (History α)) (fixed : settled p)
    (u v h : World Public) (e : End (History α)) :
    BelaySqlite.allowed p u e ↔ replay (world v h) p = e := by
  cases p with
  | ret => rfl
  | gap | ask => contradiction

/-- For a binary tree with immediate answers, every allowed end is the
first or last replay. Proof sketch: split the bounded index and use the
terminal condition in the selected continuation. -/
private theorem endpoints (p : BelayFoundations.Exec.Program Ops (History α)) (shape : binary p)
    (u : World Public) (e : End (History α)) (ok : BelaySqlite.allowed p u e) :
    replay (world u first) p = e ∨ replay (world u last) p = e := by
  cases p with
  | ret | gap => contradiction
  | ask op k =>
    cases op with
    | read => contradiction
    | choose d =>
      rw [binary, decide_eq_true_eq] at shape
      obtain ⟨size, left, right⟩ := shape
      obtain ⟨_, ⟨i, _, rfl⟩, ok⟩ := ok
      have ends : i = 0 ∨ i = Fin.last d.last := by
        change Fin (d.last + 1) at i
        have bound := i.isLt
        rcases Nat.eq_zero_or_pos i.val with hz | hp
        · exact .inl (Fin.ext hz)
        · exact .inr (Fin.ext (show i.val = d.last by omega))
      rcases ends with rfl | rfl
      · exact .inl ((immediate _ left u u first e).mp ok)
      · exact .inr ((immediate _ right u u last e).mp ok)

/-- At every public world the chooser returns exactly the low or high
reply sequence and its associated value. No gap or third continuation is
possible. Proof sketch: check the binary shape by reduction, then eliminate
the hidden index. The earlier witnesses show that both outcomes occur. -/
theorem chooser_only (u : World Public) (e : End (History Nat))
    (ok : BelaySqlite.allowed (tree (chooser.interp interface)) u e) :
    answer e = some low ∨ answer e = some high := by
  have shape : binary (tree (chooser.interp interface)) = true := by rfl'
  rcases endpoints _ shape u e ok with rfl | rfl
  · left; rfl'
  · right; rfl'

/-- If the compiled client directly returns a history, that sample is its
only allowed end in any public world. Proof by inspecting the root. -/
theorem only (p : Sql α) (ctx : ExecutionContext) (fixed : settled (tree p ctx))
    (u : World Public) (e : End (History α)) :
    BelaySqlite.allowed (tree p ctx) u e ↔ sampled p ctx = e := by
  exact immediate _ fixed u first first e

/-- The duplicate fails with constraint code 19 and the next statement
still returns 9. There is only one possible history. Proof by reduction. -/
theorem error_continues :
    settled (tree (afterError.interp interface)) = true ∧
    answer (sampled (afterError.interp interface) start) =
      some ([.error 19, .rows [[9]]], 9) := by constructor <;> rfl'

/-- The first request of the clock client. This keeps the original
syntax and values, including the absence of bindings. -/
def stampRequest : Option BelaySqlite.Request :=
  match afterClock.interp interface with
  | .pure _ => none
  | .exec stmt vs _ => some ⟨stmt, vs⟩

/-- With no clock the only history stops at the timestamp request. The
session before that request is intact and no reply or follow-up occurs.
Proof sketch: reduce the compiled tree and the stopped history. -/
theorem clock_stops :
    settled (tree (afterClock.interp interface) startUndated) = true ∧
    ∃ q, stampRequest = some q ∧ sampled (afterClock.interp interface) startUndated =
      .value (.stopped q (view (original startUndated)) "Supply a clock for this statement") := by
  exact ⟨by rfl', stampRequest.get (by rfl'), by rfl', by rfl'⟩

/-- A successful unit client exposes the delivered replies. A caller can
also observe whether a transaction is open at return. -/
def observe (snapshot : Bool) : End (History Unit) → Option (List Reply × Bool)
  | .gap _ => none
  | .value h => h.completed.map fun pair => (h.replies, snapshot && pair.2.connection.snapshot.isSome)

/-- BEGIN and the no-op DELETE each have a single successful history and
agree when snapshots are hidden. Proof by reducing both clients. -/
theorem ignoring_snapshot :
    settled (tree opens) = true ∧ settled (tree keeps) = true ∧
    observe false (sampled opens start) = some ([.done 0], false) ∧
    observe false (sampled keeps start) = some ([.done 0], false) := by
  exact ⟨by rfl', by rfl', by rfl', by rfl'⟩

/-- Observing the transaction distinguishes the same two programs.
Proof sketch: compare their final snapshot flags by reduction. -/
theorem observing_snapshot :
    observe true (sampled opens start) ≠ observe true (sampled keeps start) := by
  decide +kernel

end SqliteMigration.Applications
