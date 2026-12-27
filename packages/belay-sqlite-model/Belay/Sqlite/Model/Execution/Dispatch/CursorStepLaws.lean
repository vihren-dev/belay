module

public import Belay.Sqlite.Model.Execution.Dispatch.CursorOrderLaws
import Belay.Sqlite.Model.Query
import Belay.Sqlite.Model.Values
import all Belay.Sqlite.Model.Execution.Dispatch.ScanCursor
import all Belay.Sqlite.Model.Execution.Dispatch.CursorOrderLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StreamScan

public section

set_option doc.verso true

/-! Once the engine order is fixed, each pull is deterministic given the
external readings. A missing reading stops only when demanded. -/

namespace Belay.Sqlite.Model.ScanCursor
open Belay.Core.Effects

variable {S F G : Type} {Scope : Type → Type → Type 1}

/-- Describe a cursor by its projection, remaining ordered occurrences and
step clock. For example, an empty suffix will complete without a demand.
The predicate leaves construction of cursors to execution. -/
def At (cursor : ScanCursor) (p : Resolved.StepProjection) (rows : List ResultRow)
    (clock : StepClock Value) : Prop :=
  cursor = ⟨p, rows, clock⟩

/-- For every input, invocation and ordered rows, a cursor satisfying
{name}`ScanInput.Starts` is at those rows with a fresh clock.
Proof sketch: both predicates identify the same cursor. -/
theorem at_start (input : ScanInput) (root : RequestScope) (rows : List ResultRow) (cursor : ScanCursor)
    (st : input.Starts root rows cursor) : cursor.At input.projection rows (.start root) := st

/-- Every concrete policy and scope handler gives this exact result at
the supplied state. Every relational scope handler admits exactly that
result. For example, a missing time can yield an unsupported outcome
instead of a row, even when other steps have readings. -/
def Implements (env : Inputs SqliteRequest.semantics G)
    (program : Program (Operations SqliteRequest S F G) Scope ScanReply)
    (s : S) (y : Result S F G ScanReply) : Prop :=
  (∀ (pick : Policy SqliteRequest.semantics) (run : Scopes Scope (Machine Id S F G)),
    program.fold (env.concrete pick run) s = y) ∧
  (∀ (spec : Scopes Scope (Machine ND S F G)) (x : Result S F G ScanReply),
    program.fold (env.relational spec) s x ↔ x = y)

/-- For any inputs and reply, a pure return has exactly that reply and
the input state. Proof sketch: unfold both returns. -/
private theorem pure_step (env : Inputs SqliteRequest.semantics G) (s : S) (reply : ScanReply) :
    Implements (Scope := Scope) (F := F) env (.ret reply) s (.ret (.ok reply) s) :=
  ⟨fun _ _ => rfl, fun _ _ => Iff.rfl⟩

/-- For any step clock, environment and reply function, a single demand
returns the function of the supplied time with unchanged state, or an
unsupported result naming the missing request. Proof sketch: the request
kind has environmental origin. Both handlers read the same answer and
propagate a missing input before the continuation. -/
private theorem ask_step (env : Inputs SqliteRequest.semantics G) (s : S) (clock : StepClock Value)
    (k : Int → ScanReply) :
    Implements (Scope := Scope) (F := F) env (.call (.left clock.question) fun ms => .ret (k ms)) s
      (match env.read clock.question with
      | none => .unsupported (env.missing clock.question.id)
      | some ms => .ret (.ok (k ms.val)) s) := by
  have external : SqliteRequest.semantics.origin clock.question.kind = .environment := by
    rw [StepClock.question_kind]; rfl
  constructor
  · intro pick run
    simp only [Program.fold, Inputs.concrete]
    unfold Inputs.choose
    simp only [external, reduceCtorEq, ↓reduceDIte]
    change Machine.resume (M := Id) (fun ms => pure (k ms))
      (env.external clock.question s) = _
    unfold Inputs.external
    cases env.read clock.question <;> rfl
  · intro spec x
    simp only [Program.fold, Inputs.relational]
    unfold Inputs.interpret
    simp only [external, reduceCtorEq, ↓reduceIte]
    change (∃ z, z = (env.external clock.question s : Result S F G Int) ∧
      Machine.resume (M := ND) (fun ms => pure (k ms)) z x) ↔ _
    rw [exists_eq_left]
    unfold Inputs.external
    cases env.read clock.question <;> rfl

/-- For any projection and clock, if all rows of a prefix are filtered,
pulling ignores that prefix and keeps the clock unchanged.
Proof sketch: unfold one filtered occurrence per induction step. -/
private theorem skip (p : Resolved.StepProjection) (clock : StepClock Value)
    (prefixRows rest : List ResultRow) (filtered : ∀ row ∈ prefixRows, p.context row = none) :
    pull (S := S) (F := F) (G := G) (Scope := Scope) p clock (prefixRows ++ rest) =
      pull p clock rest := by
  induction prefixRows with
  | nil => rfl
  | cons row rows ih =>
    rw [List.cons_append, pull, filtered row (by simp)]
    exact ih fun r m => filtered r (List.mem_cons_of_mem _ m)

/-- For every cursor and environment, when all remaining occurrences are
filtered, including the empty suffix, both handlers return completion
with the same state. Proof sketch: remove the prefix and use the empty
branch of the pull. -/
theorem step_done (env : Inputs SqliteRequest.semantics G) (s : S)
    {cursor : ScanCursor} {p : Resolved.StepProjection} {clock : StepClock Value} {rows : List ResultRow}
    (atRows : cursor.At p rows clock) (filtered : ∀ row ∈ rows, p.context row = none) :
    Implements (Scope := Scope) (F := F) env cursor.step s (.ret (.ok .done) s) := by
  unfold At at atRows
  subst cursor
  have skipped := skip (S := S) (F := F) (G := G) (Scope := Scope) p clock rows [] filtered
  simp only [List.append_nil] at skipped
  simp only [step, skipped, pull]
  exact pure_step ..

/-- Interpret one projected row as a host reply. A missing time is an
interpreter gap. A fault ends delivery. Only a row returns a successor
cursor, advancing the projected clock once. -/
private def observe (env : Inputs SqliteRequest.semantics G) (s : S)
    (p : Resolved.StepProjection) (rest : List ResultRow) :
    Except Resolved.DemandFailure (ResultRow × StepClock Value) → Result S F G ScanReply
  | .error (.missing id) => .unsupported (env.missing id)
  | .error (.fault f) => .ret (.ok (.failed (.fault f))) s
  | .ok (row, next) => .ret (.ok (.row row ⟨p, rest, next.advance⟩)) s

/-- For any visible occurrence both handlers observe exactly one direct
projection with the environment at this step, including clock-free
faults and missing input.

Proof sketch: {name}`Resolved.StepProjection.project_probe` fixes a
completed probe. Otherwise apply
{name}`ask_step`. With a supplied reading the retry sees the same clock
as direct projection and cannot report it missing. Without a reading both
executions stop on the same request. -/
private theorem first_visible (env : Inputs SqliteRequest.semantics G) (s : S)
    (p : Resolved.StepProjection) (clock : StepClock Value) (cells : ResultRow) (rest : List ResultRow)
    (ctx : Resolved.EvalContext) (visible : p.context cells = some ctx)
    : Implements (Scope := Scope) (F := F) env (pull p clock (cells :: rest)) s
      (observe env s p rest (p.project (fun q => env.read q) ctx cells clock)) := by
  simp only [pull, visible]
  cases trial : p.project (fun _ => none) ctx cells clock with
  | ok pair =>
    rw [p.project_probe clock ctx cells (fun q => env.read q) (by intro i; rw [trial]; intro bad; cases bad), trial]
    cases pair
    exact pure_step ..
  | error e =>
    cases e with
    | fault f =>
      rw [p.project_probe clock ctx cells (fun q => env.read q) (by intro i; rw [trial]; intro bad; cases bad), trial]
      exact pure_step ..
    | missing id =>
      have same := (p.project_missing clock ctx cells trial).1
      let k := fun ms => reply p rest (p.project (StepClock.fromReadings fun i =>
        if i = clock.question.id then some ms else none) ctx cells clock)
      have ask := ask_step (F := F) (Scope := Scope) env s clock k
      cases read : env.read clock.question with
      | none =>
        rw [read] at ask
        rw [p.project_eq clock ctx cells (a := fun q => env.read q) (b := fun _ => none) read, trial, same]
        exact ask
      | some ms =>
        rw [read] at ask
        have valid : clock.question.kind.permits ms.val := ms.property
        let src := StepClock.fromReadings fun i => if i = clock.question.id then some ms.val else none
        have one : src clock.question = some ms := by
          simp [src, StepClock.fromReadings, valid]
          rfl
        rw [p.project_eq clock ctx cells (a := fun q => env.read q) (b := src) (read.trans one.symm)]
        change Implements _ _ _ (.ret (.ok (reply p rest (p.project src ctx cells clock))) s) at ask
        cases result : p.project src ctx cells clock with
        | ok pair => rw [result] at ask; cases pair; exact ask
        | error e =>
          cases e with
          | fault f => rw [result] at ask; exact ask
          | missing i =>
            have bad := (p.project_missing clock ctx cells result).2
            rw [one] at bad
            contradiction

variable (env : Inputs SqliteRequest.semantics G) (s : S)
section
variable {cursor : ScanCursor} {p : Resolved.StepProjection} {clock : StepClock Value}
variable {skipped rest : List ResultRow} {cells : ResultRow} {ctx : Resolved.EvalContext}
variable (atRows : cursor.At p (skipped ++ cells :: rest) clock)
variable (filtered : ∀ row ∈ skipped, p.context row = none) (visible : p.context cells = some ctx)
include atRows filtered visible

/-- After any filtered prefix, both handlers give the visible
projection using the original step clock. Proof sketch: remove the
prefix, then apply single-row projection agreement. -/
private theorem step_visible :
    Implements (Scope := Scope) (F := F) env cursor.step s
      (observe env s p rest (p.project (fun q => env.read q) ctx cells clock)) := by
  unfold At at atRows
  subst cursor
  simp only [step, skip p clock skipped _ filtered]
  exact first_visible env s p clock cells rest ctx visible

/-- For a cursor with a filtered prefix followed by a visible occurrence,
if that projection succeeds both handlers return the row with unchanged
state and a cursor on exactly the remaining suffix. The advanced clock
has the original step index plus one and retains the projected clock's
lookup at every site.

Proof sketch: specialize the first visible result to success and apply
{name}`StepClock.index_advance` and {name}`StepClock.lookup_advance`. -/
theorem step_row {row : ResultRow} {next : StepClock Value}
    (result : p.project (fun q => env.read q) ctx cells clock = .ok (row, next)) :
    ∃ c, Implements (Scope := Scope) (F := F) env cursor.step s (.ret (.ok (.row row c)) s) ∧
      c.At p rest next.advance ∧ next.advance.index = clock.index + 1 ∧
      ∀ site, next.advance.lookup site = next.lookup site := by
  have law := step_visible (Scope := Scope) (F := F) env s atRows filtered visible
  rw [result] at law
  have same := p.project_question clock ctx cells result
  have index := ((StepClock.question_eq_iff next clock).mp (congrArg Request.id same)).1
  exact ⟨_, law, rfl, next.index_advance.trans (congrArg (· + 1) index), next.lookup_advance⟩

/-- For every first visible projection that reports a fault, including
an uncertain fault, both handlers return the same failure without a
successor. Proof sketch: specialize the visible projection to a fault. -/
theorem step_fault {fault : Resolved.Fault}
    (result : p.project (fun q => env.read q) ctx cells clock = .error (.fault fault)) :
    Implements (Scope := Scope) (F := F) env cursor.step s (.ret (.ok (.failed (.fault fault))) s) := by
  have law := step_visible (Scope := Scope) (F := F) env s atRows filtered visible
  rw [result] at law
  exact law

/-- For a cursor with a filtered prefix followed by a visible occurrence,
if that projection reports missing time, the identifier is the current
clock question's identifier, the environment lacks that reading and
both handlers stop on the corresponding missing input.
Proof sketch: specialize the visible projection to the missing input. -/
theorem step_missing {id : RequestId}
    (result : p.project (fun q => env.read q) ctx cells clock = .error (.missing id)) :
    id = clock.question.id ∧ env.read clock.question = none ∧
      Implements (Scope := Scope) (F := F) env cursor.step s (.unsupported (env.missing id)) := by
  have law := step_visible (Scope := Scope) (F := F) env s atRows filtered visible
  rw [result] at law
  exact ⟨(p.project_missing clock ctx cells result).1, (p.project_missing clock ctx cells result).2, law⟩

end

/-- Count unconsumed input occurrences, including rows the filter
may skip. Zero means the next pull completes without a demand. -/
def remainingCount (cursor : ScanCursor) := cursor.remaining.length

/-- Every input list is either entirely filtered or has a first visible
occurrence. Proof sketch: induct over the list, retaining the prefix
when the current row has no context. -/
private theorem divide (p : Resolved.StepProjection) (rows : List ResultRow) :
    (∀ row ∈ rows, p.context row = none) ∨
    ∃ skipped cells rest ctx, rows = skipped ++ cells :: rest ∧
      (∀ row ∈ skipped, p.context row = none) ∧ p.context cells = some ctx := by
  induction rows with
  | nil => exact .inl (by simp)
  | cons row rows ih =>
    cases h : p.context row with
    | some ctx => exact .inr ⟨[], row, rows, ctx, rfl, by simp, h⟩
    | none =>
      rcases ih with all | ⟨skipped, cells, rest, ctx, rfl, filtered, visible⟩
      · exact .inl (by simp [h]; exact all)
      · exact .inr ⟨row :: skipped, cells, rest, ctx, rfl, by simp [h]; exact filtered, visible⟩

/-- Every cursor and fixed environment gives exactly one result under
both interpreters. For any row returned with unchanged state,
{name}`remainingCount` strictly decreases on its successor. A fault, missing time or completion produces no
row and imposes no progress obligation.

Proof sketch: split off the filtered prefix and classify the first
visible projection. In the successful case the returned cursor carries
the strict suffix following the projected occurrence. -/
theorem step_progress (cursor : ScanCursor) :
    ∃ result, Implements (Scope := Scope) (F := F) env cursor.step s result ∧
      ∀ row next, result = .ret (.ok (.row row next)) s →
        remainingCount next < remainingCount cursor := by
  obtain ⟨p, rows, clock⟩ := cursor
  rcases divide p rows with all | ⟨skipped, cells, rest, ctx, rfl, filtered, visible⟩
  · exact ⟨_, step_done env s (p := p) (clock := clock) rfl all, by intro _ _ bad; cases bad⟩
  cases result : p.project (fun q => env.read q) ctx cells clock with
  | error e =>
    cases e with
    | fault =>
      exact ⟨_, step_fault env s rfl filtered visible result, by intro _ _ bad; cases bad⟩
    | missing =>
      exact ⟨_, (step_missing env s rfl filtered visible result).2.2, by intro _ _ bad; cases bad⟩
  | ok pair =>
    obtain ⟨row, next⟩ := pair
    obtain ⟨c, law, atNext, _⟩ := step_row (Scope := Scope) (F := F) env s
      (rest := rest) (clock := clock) rfl filtered visible result
    refine ⟨_, law, ?_⟩
    rintro _ _ eq
    cases eq
    unfold At at atNext
    subst c
    simp [remainingCount]
    omega

end Belay.Sqlite.Model.ScanCursor
