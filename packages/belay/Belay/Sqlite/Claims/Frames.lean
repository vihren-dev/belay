import Belay.Sqlite.Claims.ReadCertificate
import Belay.Sqlite.Claims.FreshSuccess
import Belay.Sqlite.Claims.MigrationSuccess

set_option doc.verso true

/-!
Preservation of a certified read by a migration (ADR 0017, S6). Preservation is the weak claim: the
read before the migration and the same read after it give the same set of branch observations. It says nothing about the final connection, the statement index or the
counters, so it is not commutation. Full commutation is a separate rule
({lit}`ReadCertificate.commutesOn` in {lit}`CertifiedQueryCommutation`). The rules here do not look into the migration: the
caller gives the connection that the migration reaches and the obligations of the certificate for it. For a
migration that is a sent script, the reached connection is the model's run of the script.
-/

namespace Belay.Sqlite
open Model

/-- For every migration, valid certificate, statement with values, predicate and context: if,
whenever the migration succeeds at the context, the obligations of the certificate hold between the
context's connection and the connection that each branch of the migration reaches, then the read of
the statement is preserved by the migration at the context ({name}`Migration.PreservesAt`). In plain
words, at a context where the predicate holds and the migration succeeds on every branch, the
statement before the migration and after it give equal sets of values and visible replies. The branches can reach different connections, and the table
can sit at a different position at each. At any other context the claim requires nothing. Proof
sketch: the obligations give equal step outputs for each branch ({name}`ReadCertificate.output_eq`),
so the sets of branch observations are equal
({name}`sendStatements_single_observations`, with equal predicates of permitted results from
{name}`runScriptPermits_iff_of_output_eq`, since the scan is no permitted result,
{name}`ReadCertificate.listed`), and {name}`Migration.translatesAt_of_observations` turns
them into preservation. -/
theorem ReadCertificate.preservesAt {μ : Type} (migration : Sql μ) {certificate : ReadCertificate}
    (valid : certificate.Valid) (statement : Syntax.Statement) (values : List Value)
    (admitted : ExecutionContext → Prop) (state : ExecutionContext)
    (obligations : Migration.Domain migration admitted state → ∀ branch,
      migration.Branch state.clock state.index state.connection branch →
        certificate.Obligations runContext statement state.connection branch.connection) :
    Migration.PreservesAt migration admitted (send ⟨[(statement, values)]⟩) state := by
  intro domain
  let read := sendStatements [(statement, values)]
  have same (branch : SqlRun μ) (ran : migration.Branch state.clock state.index state.connection branch) :
      ∀ observation, (∃ result, read.Branch state.clock state.index state.connection result ∧ result.observation = observation) ↔
        ∃ result, read.Branch state.clock (state.index + branch.outputs.length) branch.connection result ∧
          result.observation = observation := by
    have cert := obligations domain branch ran
    obtain ⟨_, _, _, _, _, found, moved, scan, _⟩ := cert.appended
    obtain ⟨_, before⟩ := ReadCertificate.step_keeps cert.originalScan (Database.tableNamed_some found).2 state.clock state.index values
    obtain ⟨_, after⟩ := ReadCertificate.step_keeps scan (Database.tableNamed_some moved).2 state.clock (state.index + branch.outputs.length) values
    exact (sendStatements_single_observations statement statement values values state.clock
      state.clock state.index (state.index + branch.outputs.length) state.connection branch.connection
      (fun _ _ _ step => (RunStep.continued.inj (step.symm.trans before)).2.2)
      (fun _ _ _ step => (RunStep.continued.inj (step.symm.trans after)).2.2)
      (fun _ ended => by cases ended.symm.trans before)
      (fun _ ended => by cases ended.symm.trans after)
      (ReadCertificate.output_eq valid cert state.clock state.index (state.index + branch.outputs.length) values)
      (runScriptPermits_iff_of_output_eq
        (ReadCertificate.output_eq valid cert state.clock state.index
            (state.index + branch.outputs.length) values)
        (ReadCertificate.listed cert.originalScan (Database.tableNamed_some found).2 state.clock
          state.index values))).2
  have actualBranch := Sql.Branch.actual migration state.clock state.index state.connection
  refine Migration.translatesAt_of_observations migration _ _ state domain.2
    fun observation => ⟨fun seen => ⟨_, actualBranch, (same _ actualBranch observation).mp seen⟩, ?_⟩
  rintro ⟨first, ran, seen⟩
  exact (same first ran observation).mpr seen

/-- For every sent script as migration, valid certificate, statement with values, predicate and context: if,
whenever the migration succeeds at the context, the obligations of the certificate hold between the
context's connection and the connection of the model's run of the script, then the read is preserved by
the migration at the context. In plain words, the reached connection is the connection of the model's run,
so the caller needs no premise about branches. Assume no statement in the script consumes a query
({name}`Syntax.Statement.consumesQuery`). Proof sketch: every branch of this sent script reaches the
connection and the output count of the model's run ({name}`sendStatements_branch_shape`), so
{name}`ReadCertificate.preservesAt` applies. -/
theorem ReadCertificate.preservesAt_send (script : Script) {certificate : ReadCertificate}
    (valid : certificate.Valid) (statement : Syntax.Statement) (values : List Value)
    (admitted : ExecutionContext → Prop) (state : ExecutionContext)
    (single : ∀ entry ∈ script.statements, entry.1.consumesQuery = false)
    (obligations : Migration.Domain (send script) admitted state →
      certificate.Obligations runContext statement state.connection
        (runScriptFrom runContext state.clock state.index state.connection script.statements).connection) :
    Migration.PreservesAt (send script) admitted (send ⟨[(statement, values)]⟩) state :=
  ReadCertificate.preservesAt (send script) valid statement values admitted state fun domain branch reached => by
    rw [(sendStatements_branch_shape _ _ _ _ branch
      single reached).1]
    exact obligations domain

/-!
Frames of programs (ADR 0017, S6). A frame claim says that an observation of the connection, for example
the rows of one table, is the same at the end of every branch of a program as at its start. Branches
include every execution of every statement, every permitted choice of an output that is a choice between
results, and every stop. The rules compose the claim over a program by its structure: a pure program,
one statement and the rest, a sequence. Each rule takes the facts about one step as a premise, so a rule
for a family of statements, such as plain writes to other tables, supplies them.
-/

/-- The frame claim for a program at a context: on every branch of the program from the context, the
observation of the final connection equals the observation of the connection of the context. In plain
words, nothing that the observation sees changes on any branch, whatever the outputs that a branch
chooses, and also when the program stops early. The observation is any function of the connection, so a
pair of observations is one observation. For example, observing the rows of one table claims that the program
does not write that table. -/
def Sql.Frame {α β : Type} (program : Sql α) (observe : Connection → β) (state : ExecutionContext) : Prop :=
  ∀ result, program.Branch state.clock state.index state.connection result →
    observe result.connection = observe state.connection

/-- A pure program keeps every observation. Proof sketch: its only branch keeps the connection. -/
theorem Sql.Frame.pure {α β : Type} (value : α) (observe : Connection → β) (state : ExecutionContext) :
    (Sql.pure value).Frame observe state := by
  intro result branch
  rw [(Sql.branch_pure_iff _ _ _ _ _).mp branch]

/-- For every statement, values, continuation and observation: the program that sends the statement and
continues keeps the observation if, for every witnessed execution of the statement, including a covered
order of an incomplete step, the execution keeps the observation, and the continuation, for every permitted choice of an output, keeps
it from the context after that execution. A step that stops the run needs no premise: it keeps the
connection. In plain words, a frame claim about a statement and what follows needs the effect of the
statement on the observation, once for each of its executions, and the claim for the rest.
Proof sketch: invert the branch. A stop keeps the connection. A continued branch passes through the chosen
execution, which keeps the observation, to a branch of the continuation, which keeps it by premise. -/
theorem Sql.Frame.exec {α β : Type} {statement : Syntax.Statement} {values : List Value}
    {rest : Reply → Sql α} {observe : Connection → β} {state : ExecutionContext}
    (keeps : ∀ found, Sql.Witnessed state.clock state.index state.connection statement values found →
        observe found.next = observe state.connection ∧
        ∀ selected, Reply.Allowed
            (runScriptPermits runContext state.clock state.index state.connection statement values)
                found.output selected →
          (rest selected).Frame observe (state.next found.output selected found.next)) :
    (Sql.exec statement values rest).Frame observe state := by
  intro result branch
  cases branch with
  | stopped step => rfl
  | covered _ member choice later =>
    obtain ⟨moved, rest⟩ := keeps _ (.inr member)
    exact (rest _ choice _ later).trans moved
  | continued step member choice later =>
    obtain ⟨moved, rest⟩ := keeps _ (.inl ⟨_, _, _, step, member⟩)
    exact (rest _ choice _ later).trans moved

/-- For every program, continuation and observation: the program followed by the continuation keeps the
observation if the program keeps it, and the continuation keeps it from the context after every branch of the
program that returns a value, for that value. A branch that stops needs nothing more, because the
continuation does not run. Proof sketch: split the branch of the sequence into a branch of the program and a
branch of the continuation ({name}`Sql.branch_bind_iff`) and join the two claims. -/
theorem Sql.Frame.bind {α γ β : Type} {program : Sql α} {next : α → Sql γ} {observe : Connection → β}
    {state : ExecutionContext}
    (first : program.Frame observe state)
    (second : ∀ ran, program.Branch state.clock state.index state.connection ran → ∀ value, ran.value = some value →
      (next value).Frame observe (state.finish ran)) :
    (program.bind next).Frame observe state := by
  intro result branch
  obtain ⟨ran, ranBranch, split⟩ := (Sql.branch_bind_iff program next _ _ _ result).mp branch
  have moved := first ran ranBranch
  cases hasValue : ran.value with
  | none => rw [hasValue] at split; subst split; exact moved
  | some value =>
    rw [hasValue] at split
    obtain ⟨last, lastBranch, rfl⟩ := split
    exact (second ran ranBranch value hasValue last lastBranch).trans moved

/-- For every program, function and observation: mapping the value of a program keeps the observation if the
program keeps it. Proof sketch: a branch of the mapped program is a branch of the program with a mapped value
({name}`Sql.branch_map_iff`). -/
theorem Sql.Frame.map {α γ β : Type} {program : Sql α} {function : α → γ} {observe : Connection → β}
    {state : ExecutionContext} (frame : program.Frame observe state) :
    (program.map function).Frame observe state := by
  intro result branch
  obtain ⟨first, firstBranch, rfl⟩ := (Sql.branch_map_iff function program _ _ _ result).mp branch
  exact frame first firstBranch

/-- For every program, observation and function of the observation: a frame claim for the observation gives
the claim for the function of it. In plain words, a claim about the rows and the catalog together gives the claim
about the rows alone. Proof sketch: equal observations have equal images. -/
theorem Sql.Frame.comp {α β γ : Type} {program : Sql α} {observe : Connection → β} {state : ExecutionContext}
    (frame : program.Frame observe state) (coarser : β → γ) : program.Frame (coarser ∘ observe) state := by
  intro result branch
  exact congrArg coarser (frame result branch)

/-! The two facts that let {lit}`sql_run` start from a standard triple (ADR 0017, S6): a triple about a
program is a claim that the program checks its postcondition from every context that meets the
precondition, and a weakest precondition of a program is its check. Both hold by definition of the
predicate transformer {name}`Belay.Sqlite.Sql.transformer`; they are stated so that the tactic uses a theorem and not a
change of the goal. -/

open Std.Do

/-- For every program, precondition on contexts and postcondition: the standard triple whose precondition
and postcondition are pure claims holds exactly when the program checks the postcondition ({name}`Sql.check`)
from every context that meets the precondition. In plain words, the triple notation adds nothing to the check
for a program of SQL. Proof sketch: both sides unfold to the same statement; the transformer of the program is
its check. -/
theorem Sql.triple_iff_check {α : Type} {program : Sql α} {pre : ExecutionContext → Prop}
    {post : α → ExecutionContext → Prop} :
    (⦃fun state => ⌜pre state⌝⦄ program ⦃⇓ value state => ⌜post value state⌝⦄) ↔
      ∀ state, pre state → program.check post state :=
  Iff.rfl

/-- For every program, postcondition and context: the weakest precondition of the program for the
postcondition holds at the context exactly when the program checks the postcondition there. In plain words,
the verification conditions that {lit}`mvcgen` leaves for a program of SQL are checks. Proof sketch: the
transformer of the program is its check. -/
theorem Sql.wp_down_iff_check {α : Type} (program : Sql α) (post : PostCond α (.arg ExecutionContext .pure))
    (state : ExecutionContext) :
    (wp⟦program⟧ post state).down ↔ program.check (fun value final => (post.1 value final).down) state :=
  Iff.rfl

open Model

/-- Whether a statement of a script is sheltered from a position when it resolves from the given state of
resolution: every successful resolution of it is a resolved statement that is sheltered
({name}`Resolved.Statement.ShelteredFrom`). A statement that resolution refuses is sheltered, because its
step stops the run without a change. -/
def Model.Syntax.Statement.ShelteredAt (position : Nat) (state : ResolveState) (statement : Syntax.Statement) : Prop :=
  ∀ resolved after, resolveStatement runContext state statement = .ok (resolved, after) →
    resolved.ShelteredFrom position

/-!
Frames of scripts of plain writes and reads (ADR 0017, S6). A script whose statements all resolve to plain
writes of other tables, or to reads, keeps the catalog, the table at a position, the snapshot of an open
transaction and the settings, on every branch of the program that sends it. The rule needs only the resolution
of each statement, not the engine; the step law is {name}`Belay.Sqlite.Model.Connection.shelter_step`.
Statements with trigger and foreign-key rules, and statements that change the catalog, are outside the rule.
-/

/-- For every position, list of statements with values and context: if every statement is sheltered from the
position at the state of resolution of the connection of the context, then the program that sends them keeps the
shelter of the position on every branch. In plain words, a script of plain writes of other tables and reads
cannot change the catalog, the table at the position, the snapshot or the settings, whatever the clock, the
counters and the outputs that its branches choose. Proof sketch: induction on the list. Each step keeps the
shelter ({name}`Connection.shelter_step`), so the state of resolution is the same for the rest
({name}`Connection.shelter_resolveState`), and {name}`Sql.Frame.exec` and {name}`Sql.Frame.map` join
the steps. -/
theorem Sql.Frame.sendStatements_sheltered (position : Nat) :
    ∀ (statements : List (Syntax.Statement × List Value)) (state : ExecutionContext),
      (∀ entry ∈ statements, entry.1.ShelteredAt position state.connection.resolveState) →
      (sendStatements statements).Frame (Connection.shelter position) state
  | [], state, _ => Sql.Frame.pure _ _ _
  | (statement, values) :: rest, state, sheltered => by
    refine Sql.Frame.exec fun found witnessed => ?_
    rcases witnessed with ⟨actual, next, others, step, member⟩ | member
    case inr =>
      rcases partialExecutions_origin member with ⟨_, _, _, _, _, _, _, _, _, _, _, _, resolution, _⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, resolution, _⟩ <;>
        rcases sheltered (statement, values) List.mem_cons_self _ _ resolution with
        ⟨_, impossible, _⟩ | ⟨_, _, impossible⟩ | ⟨_, impossible⟩ <;> contradiction
    have shape : ∀ resolved after,
        resolveStatement runContext state.connection.resolveState statement = .ok (resolved, after) →
        resolved.ShelteredFrom position := sheltered (statement, values) (by simp)
    have resolves : ∃ resolved after,
        resolveStatement runContext state.connection.resolveState statement = .ok (resolved, after) := by
      obtain ⟨resolved, after, value, same, -⟩ := runScriptStep_continued_spec step
      exact ⟨resolved, after, same⟩
    obtain ⟨resolved, after, ok⟩ := resolves
    obtain ⟨noOthers, kept⟩ := Connection.shelter_step ok (shape _ _ ok) step
    subst noOthers
    simp only [RunStep.executions, List.mem_singleton] at member
    subst member
    refine ⟨kept, fun selected _ => ?_⟩
    refine Sql.Frame.map (Sql.Frame.sendStatements_sheltered position rest _ fun entry member => ?_)
    have same := Connection.shelter_resolveState kept
    simp only [ExecutionContext.next]
    rw [same]
    exact sheltered entry (List.mem_cons_of_mem _ member)

end Belay.Sqlite
