import Belay.Sqlite.Programs.StatementRunLaws.ReadCertificate
import Belay.Sqlite.Programs.Reasoning.SendStatementsBranches
import Belay.Sqlite.Programs.Claims.SingleStatementObservations
import Belay.Sqlite.Programs.Reasoning.MigrationPatternAfter

set_option doc.verso true

/-!
Preservation of a certified read by a migration (ADR 0017, S6). Preservation is the weak claim: the
read before the migration and the same read after it give the same value, the same visible outputs and the
same set of branch observations. It says nothing about the final connection, the statement index or the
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
statement before the migration and after it give equal values and visible outputs on the actual run
and on every raw and concrete branch. The branches can reach different connections, and the table
can sit at a different position at each. At any other context the claim requires nothing. Proof
sketch: the obligations give equal step outputs for each branch ({name}`ReadCertificate.output_eq`),
so the actual observations and the sets of branch observations are equal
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
      (read.runFrom state.clock state.index state.connection).observation =
        (read.runFrom state.clock (state.index + branch.outputs.length) branch.connection).observation ∧
      ∀ observation, (∃ result, read.Branch state.clock state.index state.connection result ∧ result.observation = observation) ↔
        ∃ result, read.Branch state.clock (state.index + branch.outputs.length) branch.connection result ∧
          result.observation = observation := by
    have cert := obligations domain branch ran
    obtain ⟨_, _, _, _, _, found, moved, scan, _⟩ := cert.appended
    obtain ⟨_, before⟩ := ReadCertificate.step_keeps cert.originalScan (Database.tableNamed_some found).2 state.clock state.index values
    obtain ⟨_, after⟩ := ReadCertificate.step_keeps scan (Database.tableNamed_some moved).2 state.clock (state.index + branch.outputs.length) values
    exact sendStatements_single_observations statement statement values values state.clock
      state.clock state.index (state.index + branch.outputs.length) state.connection branch.connection
      (fun _ _ _ step => (RunStep.continued.inj (step.symm.trans before)).2.2)
      (fun _ _ _ step => (RunStep.continued.inj (step.symm.trans after)).2.2)
      (ReadCertificate.output_eq valid cert state.clock state.index (state.index + branch.outputs.length) values)
      (runScriptPermits_iff_of_output_eq
        (ReadCertificate.output_eq valid cert state.clock state.index
            (state.index + branch.outputs.length) values)
        (ReadCertificate.listed cert.originalScan (Database.tableNamed_some found).2 state.clock
          state.index values))
  have actualBranch := Sql.Branch.actual migration state.clock state.index state.connection
  refine Migration.translatesAt_of_observations migration _ _ state domain.2
    (same _ actualBranch).1 fun observation => ⟨fun seen => ⟨_, actualBranch, ((same _ actualBranch).2 observation).mp seen⟩, ?_⟩
  rintro ⟨first, ran, seen⟩
  exact ((same first ran).2 observation).mpr seen

/-- For every sent script as migration, valid certificate, statement with values, predicate and context: if,
whenever the migration succeeds at the context, the obligations of the certificate hold between the
context's connection and the connection of the model's run of the script, then the read is preserved by
the migration at the context. In plain words, the reached connection is the connection of the model's run,
so the caller needs no premise about branches, only that no statement of the script is written as INSERT
from a query ({name}`ScriptConditionsWith.of_not_insertSelect`). Proof sketch: every branch of a sent script reaches the
connection and the output count of the model's run ({name}`sendStatements_branch_shape`), so
{name}`ReadCertificate.preservesAt` applies. -/
theorem ReadCertificate.preservesAt_send (script : Script) {certificate : ReadCertificate}
    (valid : certificate.Valid) (statement : Syntax.Statement) (values : List Value)
    (admitted : ExecutionContext → Prop) (state : ExecutionContext)
    (single : ∀ entry ∈ script.statements, entry.1.isInsertSelect = false)
    (obligations : Migration.Domain (send script) admitted state →
      certificate.Obligations runContext statement state.connection
        (runScriptFrom runContext state.clock state.index state.connection script.statements).connection) :
    Migration.PreservesAt (send script) admitted (send ⟨[(statement, values)]⟩) state :=
  ReadCertificate.preservesAt (send script) valid statement values admitted state fun domain branch reached => by
    rw [(sendStatements_branch_shape _ _ _ _ branch
      (ScriptConditionsWith.of_not_insertSelect runContext _ _ _ _ single) reached).1]
    exact obligations domain

end Belay.Sqlite
