import Belay.Sqlite.Programs.Scripts.ProgramRun

set_option doc.verso true

/-! Successful-result observations of a run (ADR 0027, D2, ADR 0034, D7): {lit}`run.returnsResult Q`
says that the run gives one statement output, which is one ranked result with the property {lit}`Q`
or a listed or permitted choice whose results all have it. The helpers over it read the bag of the
rows ({lit}`run.returnsBag rows`, {lit}`run.returnsRows P`) or each list that a result permits
({lit}`run.returnsLists P`). {lit}`run.returnsError E` says that the one output is an error with a
code that satisfies {lit}`E`. Each one is decidable when its property is, so {lit}`decide` checks
it on a concrete database with listed results. For {lit}`returnsLists`, the decision checks each
order of the rows of
each tie group, so it suits only small groups. -/

namespace Belay.Sqlite

open Belay.Sqlite.Model

/-- {lit}`run.returnsResult Q`: the run gave a value, and it has exactly one output, which returns
a ranked result with the property {lit}`Q` ({name}`Output.returnsResult`). In terms of the formula:

* the value of the run is some value, so no statement ended the run;
* the outputs are one output: {name}`Output.rows` with a ranked result that satisfies {lit}`Q`, or
  {name}`Output.oneOf` with a nonempty list of ranked results that all satisfy {lit}`Q`, or
  {name}`Output.permitted` where the sample and each result admitted by {name}`Run.permits`
  satisfy {lit}`Q`.

An error, {name}`Output.done`, {name}`Output.unmodeled`, an empty choice, no output and more than
one output are all false, for every {lit}`Q`. A ranked result ({name}`Bags.Ranked`) is a list of
tie groups, each a bag of rows. For example, the run of {lit}`SELECT 1` returns the result
{lit}`[{[1]}]`: one group with the row {lit}`[1]`. Use {lit}`fun _ => True` when only a successful
result matters. -/
def Run.returnsResult {α : Type} (run : Run α) (property : Bags.Ranked (List Value) → Prop) : Prop :=
  run.value.isSome = true ∧ match run.outputs with
    | [output] => output.returnsResult run.permits property
    | [] | _ :: _ :: _ => False

/-- {lit}`run.returnsBag rows`: the run returns a result ({name}`Run.returnsResult`), and each
ranked result that SQLite may give has the rows {lit}`rows` in some order: the bag of all its rows
({name}`Bags.Ranked.toBag`) is the bag of {lit}`rows`. The claim says nothing about the order of
the rows. For example, the run of {lit}`SELECT a FROM t` over the rows 2 and 1 returns the bag of
{lit}`[[1], [2]]`. -/
abbrev Run.returnsBag {α : Type} (run : Run α) (rows : List (List Value)) : Prop :=
  run.returnsResult fun result => result.toBag = Bags.Bag.ofList rows

/-- {lit}`run.returnsLists P`: the run returns a result ({name}`Run.returnsResult`), and each list
of rows that SQLite may give for it has the property {lit}`P`: each list that a ranked result
permits ({name}`Bags.Ranked.arrange`). This is the claim of an application that reads the rows in
the order that SQLite gives them. It is decidable when {lit}`P` is: the decision checks each order
of each group, so {lit}`decide` suits it only for small groups. Use {name}`Run.returnsBag` or
{name}`Run.returnsResult` when the claim does not depend on the order. -/
abbrev Run.returnsLists {α : Type} (run : Run α) (property : List (List Value) → Prop) : Prop :=
  run.returnsResult fun result => ∀ rows, result.arrange rows → property rows

/-- {lit}`run.returnsRows P`: the run returns a result ({name}`Run.returnsResult`) in which each row
of the bag of its rows ({name}`Bags.Ranked.toBag`) satisfies {lit}`P`, for each result that the
model permits. A result without rows satisfies it, so this claim does not say that a row exists;
combine it with {name}`Run.returnsResult` for that. -/
abbrev Run.returnsRows {α : Type} (run : Run α) (property : List Value → Prop) : Prop :=
  run.returnsResult fun result => ∀ row ∈ result.toBag, property row

/-- {lit}`run.returnsError E`: the run gave a value, and it has exactly one output, which is an error
({name}`Output.error`) with a result code that satisfies {lit}`E` ({name}`Output.returnsError`).
Every other output, no output and more than one output are false. Use {lit}`fun _ => True` for any
error. -/
def Run.returnsError {α : Type} (run : Run α) (property : Nat → Prop) : Prop :=
  run.value.isSome = true ∧ match run.outputs with
    | [output] => output.returnsError property
    | [] | _ :: _ :: _ => False

noncomputable instance {α : Type} (run : Run α) (property : Bags.Ranked (List Value) → Prop)
    [DecidablePred property] :
    Decidable (run.returnsResult property) :=
  match outputs : run.outputs with
  | [output] =>
    if found : run.value.isSome = true ∧ output.returnsResult run.permits property then
      isTrue ⟨found.1, by rw [outputs]; exact found.2⟩
    else isFalse fun ⟨valued, holds⟩ => found ⟨valued, by rw [outputs] at holds; exact holds⟩
  | [] | _ :: _ :: _ => isFalse fun ⟨_, holds⟩ => by rw [outputs] at holds; exact holds

instance {α : Type} (run : Run α) (property : Nat → Prop) [DecidablePred property] :
    Decidable (run.returnsError property) :=
  match outputs : run.outputs with
  | [output] =>
    if found : run.value.isSome = true ∧ output.returnsError property then
      isTrue ⟨found.1, by rw [outputs]; exact found.2⟩
    else isFalse fun ⟨valued, holds⟩ => found ⟨valued, by rw [outputs] at holds; exact holds⟩
  | [] | _ :: _ :: _ => isFalse fun ⟨_, holds⟩ => by rw [outputs] at holds; exact holds

/-- For every run and property, {name}`Run.returnsResult` holds exactly when the value of the run is
some value and the outputs are one output that returns a result with the property. Proof sketch: by
the cases of the output list. -/
theorem Run.returnsResult_iff {α : Type} (run : Run α) (property : Bags.Ranked (List Value) → Prop) :
    run.returnsResult property ↔
      run.value.isSome = true ∧ ∃ output, run.outputs = [output] ∧
          output.returnsResult run.permits property := by
  unfold Run.returnsResult
  split <;> simp_all

/-- For every run and two properties {lit}`P` and {lit}`Q` of a result: if every result with
{lit}`P` has {lit}`Q`, a run that returns a result with {lit}`P` returns a result with {lit}`Q`. For
example, a result whose bag of rows is the bag of a list has as many rows as the list. Proof sketch:
the same output, and for a choice the same nonempty list of results. -/
theorem Run.returnsResult.mono {α : Type} {run : Run α} {stronger weaker : Bags.Ranked (List Value) → Prop}
    (holds : run.returnsResult stronger) (implies : ∀ result, stronger result → weaker result) :
    run.returnsResult weaker := by
  obtain ⟨valued, output, outputs, returned⟩ := (Run.returnsResult_iff run stronger).mp holds
  refine (Run.returnsResult_iff run weaker).mpr ⟨valued, output, outputs, ?_⟩
  cases output with
  | rows found => exact implies found returned
  | oneOf results => exact ⟨returned.1, fun result member => implies result (returned.2 result member)⟩
  | permitted sample => exact ⟨implies sample returned.1, fun r h => implies r (returned.2 r h)⟩
  | done _ | error _ | unmodeled _ => exact returned

/-- For every run and property, {name}`Run.returnsError` holds exactly when the value of the run is
some value and the outputs are one output that is an error with a code that has the property. Proof
sketch: by the cases of the output list. -/
theorem Run.returnsError_iff {α : Type} (run : Run α) (property : Nat → Prop) :
    run.returnsError property ↔
      run.value.isSome = true ∧ ∃ output, run.outputs = [output] ∧ output.returnsError property := by
  unfold Run.returnsError
  split <;> simp_all

end Belay.Sqlite
