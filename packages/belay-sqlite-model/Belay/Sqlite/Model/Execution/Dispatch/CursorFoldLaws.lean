module

public import Belay.Sqlite.Model.Execution.Dispatch.CursorStepLaws
import Belay.Sqlite.Model.Query
import Belay.Sqlite.Model.Values
import all Belay.Sqlite.Model.Execution.Dispatch.ScanCursor
import all Belay.Sqlite.Model.Execution.Dispatch.CursorStepLaws

public section

set_option doc.verso true

/-! Repeated concrete host pulls agree with streaming delivery, including
the precise stop or failure after any visible prefix. -/

namespace Belay.Sqlite.Model.ScanCursor
open Belay.Core.Effects

variable {Scope : Type → Type → Type 1}
variable (env : Inputs SqliteRequest.semantics RequestId) (pick : Policy SqliteRequest.semantics)
  (scope : Scopes Scope (Machine Id Unit Empty RequestId))

/-- Collect concrete step replies up to a host limit. Use a request ID
for each missing input, unit host state and no modeled control exits.
A zero limit issues no pull. Completion, fault and missing input end
delivery, preserving rows already received. Only divergence would
produce no output. Each row consumes at least one input occurrence
by {name}`step_progress`, which justifies recursion. -/
def foldSteps (cursor : ScanCursor) (limit : Option Nat) : Option Resolved.StepProjection.Output :=
  if limit = some 0 then some ⟨[], .stopped cursor.clock⟩
  else
    match _eq : cursor.step.fold (env.concrete pick scope) () with
    | .ret (.ok .done) _ => some ⟨[], .finished cursor.clock⟩
    | .ret (.ok (.failed reason)) _ => some ⟨[], .failed reason⟩
    | .ret (.ok (.row cells next)) _ =>
      (foldSteps next (limit.map Nat.pred)).map fun tail => ⟨cells :: tail.rows, tail.status⟩
    | .unsupported id => some ⟨[], .failed (.missing id)⟩
    | .ret (.error e) _ => nomatch e
    | .diverged => none
termination_by cursor.remainingCount
decreasing_by
  obtain ⟨r, law, progress⟩ := step_progress (F := Empty) (Scope := Scope) env () cursor
  exact progress cells next ((law.1 pick scope).symm.trans _eq)

/-- For each cursor and host limit, expose the next pull independently
of its termination proof. Proof sketch: split on the limit and the
concrete reply, eliminating the impossible control exit. -/
private theorem unfold_steps (cursor : ScanCursor) (limit : Option Nat) :
    foldSteps env pick scope cursor limit =
  if limit = some 0 then some ⟨[], .stopped cursor.clock⟩
  else
    match cursor.step.fold (env.concrete pick scope) () with
    | .ret (.ok .done) _ => some ⟨[], .finished cursor.clock⟩
    | .ret (.ok (.failed reason)) _ => some ⟨[], .failed reason⟩
    | .ret (.ok (.row cells next)) _ =>
      (foldSteps env pick scope next (limit.map Nat.pred)).map fun tail => ⟨cells :: tail.rows, tail.status⟩
    | .unsupported id => some ⟨[], .failed (.missing id)⟩
    | .ret (.error e) _ => nomatch e
    | .diverged => none
    := by
  rw [foldSteps]
  split
  · rfl
  · split <;> first | exact Empty.elim (by assumption) | rename_i eq; rw [eq]

/-- For every cursor at the given projection, ordered input and clock,
assume every missing request retains its ID and the handler agrees
with the supplied source on clock questions. Then collecting concrete
steps for any policy, scope handler and limit gives exactly the aggregate
streaming output. No claim concerns buffering or a different source.

Proof sketch: induct on input occurrences. Stopping uses no further
time. A filtered head changes neither side. For the first visible row,
{name}`Resolved.StepProjection.project_eq` gives the same projection.
Use the fault and missing-input laws on failure. On a delivered row,
{name}`step_row` supplies the exact suffix and advanced clock needed
for the induction hypothesis. -/
theorem foldSteps_eq {cursor : ScanCursor} {p : Resolved.StepProjection}
    {rows : List ResultRow} {clock : StepClock Value} (atRows : cursor.At p rows clock)
    (missing : ∀ id, env.missing id = id) (source : StepClock.Source)
    (same : ∀ s : StepClock Value, env.read s.question = source s.question) (limit : Option Nat) :
    foldSteps env pick scope cursor limit =
      some (p.deliver source .stream clock rows limit) := by
  induction rows generalizing cursor clock limit with
  | nil =>
    have done := (step_done (Scope := Scope) (F := Empty) env () atRows (by simp)).1 pick scope
    rw [unfold_steps]
    split
    · rename_i h; rw [h, p.stream_zero source]; unfold At at atRows; subst cursor; rfl
    · rename_i h; rw [done, p.stream_nil source _ _ h]; unfold At at atRows; subst cursor; rfl
  | cons cells rest ih =>
    cases h : p.context cells with
    | none =>
      rw [p.stream_skip source _ _ _ h]
      let tail := ScanCursor.mk p rest clock
      have skipped : cursor.step (S := Unit) (G := RequestId) (F := Empty) (Scope := Scope) =
          tail.step := by
        unfold At at atRows
        subst cursor
        simp only [step, pull, h, tail]
      rw [← ih (cursor := tail) rfl, unfold_steps, unfold_steps env pick scope tail, skipped]
      unfold At at atRows
      subst cursor
      rfl
    | some ctx =>
      by_cases zero : limit = some 0
      · rw [zero, unfold_steps, ite_eq_left rfl, p.stream_zero source]
        unfold At at atRows
        subst cursor
        rfl
      rw [unfold_steps, ite_eq_right zero]
      have eq := p.project_eq clock ctx cells (a := source) (b := fun q => env.read q) (same clock).symm
      cases projected : p.project (fun q => env.read q) ctx cells clock with
      | error reason =>
        rw [p.stream_fail source _ _ _ h (eq.trans projected) zero]
        cases reason with
        | missing id =>
          have gap := (step_missing (Scope := Scope) (F := Empty) (skipped := []) (rest := rest)
            env () atRows (by simp) h projected).2.2.1 pick scope
          rw [gap, missing]
        | fault fault =>
          have err := (step_fault (Scope := Scope) (F := Empty) (skipped := []) (rest := rest)
            env () atRows (by simp) h projected).1 pick scope
          rw [err]
      | ok pair =>
        obtain ⟨row,next⟩ := pair
        obtain ⟨c, law, suffix, _⟩ := step_row (Scope := Scope) (F := Empty) (skipped := [])
          (rest := rest) env () atRows (by simp) h projected
        rw [p.stream_row source _ _ _ h (eq.trans projected) zero, law.1 pick scope]
        simp only [ih suffix, Option.map_some]

/-- For every input, root and concrete handler preserving missing IDs,
one opening selects a permutation and a fresh cursor. For every host
limit that same order yields the aggregate streamed output, including
any earlier failure. Proof sketch: use {name}`ScanInput.open_concrete`
once and then {name}`foldSteps_eq` for all limits. -/
theorem open_fold (input : ScanInput) (root : RequestScope) (missing : ∀ id, env.missing id = id) :
    ∃ rows cursor, rows.Perm input.rows ∧
      (input.openCursor root).fold (env.concrete pick scope) () = .ret (.ok (some cursor)) () ∧
      ∀ limit, foldSteps env pick scope cursor limit =
        some (input.projection.deliver (fun q => env.read q) .stream (.start root) rows limit) := by
  obtain ⟨rows, cursor, perm, start, opened⟩ := input.open_concrete root () env pick scope
  exact ⟨rows, cursor, perm, opened, foldSteps_eq env pick scope (at_start input root rows cursor start) missing
    (fun q => env.read q) (fun _ => rfl)⟩

/-- Give a cursor interpreter the same validated clock as aggregate
delivery. Missing readings keep their IDs. For example, an empty
source can still deliver a row with no clock demand. This adapter
provides no environmental answers for other request kinds. -/
def clockInputs (source : StepClock.Source) : Inputs SqliteRequest.semantics RequestId where
  read := fun {X} q => match X, q with
    | _, ⟨i, .clock⟩ => source ⟨i, .clock⟩
    | _, ⟨_, .permutation _⟩ | _, ⟨_, .randomBytes _⟩ | _, ⟨_, .select ..⟩ => none
  missing := id

/-- For every cursor at a specified input and clock, every source and
every limit, repeated concrete pulls with {name}`clockInputs` agree
with {name}`Resolved.StepProjection.deliver` in streaming mode.
Proof sketch: specialize {name}`foldSteps_eq`. Each clock question
has clock kind, so the adapter forwards exactly the given reading. -/
theorem foldSteps_source (source : StepClock.Source) {cursor : ScanCursor} {p : Resolved.StepProjection}
    {rows : List ResultRow} {clock : StepClock Value} (atRows : cursor.At p rows clock) (limit : Option Nat) :
    foldSteps (clockInputs source) pick scope cursor limit = some (p.deliver source .stream clock rows limit) := by
  let supplied : StepClock.Source := fun q => (clockInputs source).read q
  have same (s : StepClock Value) : supplied s.question = source s.question := by
    have kind := s.question_kind
    generalize s.question = q at *
    obtain ⟨i,k⟩ := q
    change k = _ at kind
    subst k
    rfl
  exact foldSteps_eq _ pick scope atRows (fun _ => rfl) source same limit

end Belay.Sqlite.Model.ScanCursor
