import Lake
open Lake DSL System

/-! The surface: the library that users import, {lit}`Belay`, with SQLite under
{lit}`Belay.Sqlite` (ADR 0016, D1). It reads SQL text with the text package below it
({lit}`belaySqliteText`), which calls the SQLite parser library as native code while a file
elaborates, so the surface's modules are precompiled too. The text package's lakefile compiles the
parser library's C code. The package has the name {lit}`belaySurface`, because the thin package
{lit}`belay` in the top-level folder of the repository requires it and has the name that users
require. -/

package belaySurface

require belaySqliteModel from "../belay-sqlite-model"
require belaySqliteText from "../belay-sqlite-text"
require plausible from git "https://github.com/leanprover-community/plausible" @ "054b228ce0ac61d767c6e71ba73a24728f191b72"

/-- The surface library. Its modules are precompiled, so that the interpreter that runs a
file's commands calls the parser library's native code. The library names its modules: a root
{lit}`Belay` would make Lake take every module under {lit}`Belay`, the model's and the text
package's too, as part of this package. -/
@[default_target]
lean_lib Belay where
  roots := #[]
  globs := #[.one `Belay,
    .one `Belay.Sqlite,
    .one `Belay.Sqlite.Check.AssertionTests,
    .one `Belay.Sqlite.Check.Budget,
    .one `Belay.Sqlite.Check.CandidateSearch,
    .one `Belay.Sqlite.Check.Candidates,
    .one `Belay.Sqlite.Check.Certificates,
    .one `Belay.Sqlite.Check.CheckedLiteral,
    .one `Belay.Sqlite.Check.Claims,
    .one `Belay.Sqlite.Check.Command,
    .one `Belay.Sqlite.Check.Data,
    .one `Belay.Sqlite.Check.Databases,
    .one `Belay.Sqlite.Check.Diagnostics,
    .one `Belay.Sqlite.Check.DocBlock,
    .one `Belay.Sqlite.Check.DocFailure,
    .one `Belay.Sqlite.Check.DocGuide,
    .one `Belay.Sqlite.Check.DocInputs,
    .one `Belay.Sqlite.Check.DocObservation,
    .one `Belay.Sqlite.Check.DocReport,
    .one `Belay.Sqlite.Check.Example,
    .one `Belay.Sqlite.Check.Explanation,
    .one `Belay.Sqlite.Check.Files,
    .one `Belay.Sqlite.Check.Hints,
    .one `Belay.Sqlite.Check.Inputs,
    .one `Belay.Sqlite.Check.Operation,
    .one `Belay.Sqlite.Check.ProgramTests,
    .one `Belay.Sqlite.Check.Proof,
    .one `Belay.Sqlite.Check.Refute,
    .one `Belay.Sqlite.Check.Replay,
    .one `Belay.Sqlite.Check.ReplaySchema,
    .one `Belay.Sqlite.Check.ReplayScript,
    .one `Belay.Sqlite.Check.ReplayValues,
    .one `Belay.Sqlite.Check.Samples,
    .one `Belay.Sqlite.Check.Screen,
    .one `Belay.Sqlite.Check.Shrink,
    .one `Belay.Sqlite.Check.Sufficient,
    .one `Belay.Sqlite.Check.ValueInputs,
    .one `Belay.Sqlite.Check.WitnessObservations,
    .one `Belay.Sqlite.Check.WitnessText,
    .one `Belay.Sqlite.Claims.Aggregates,
    .one `Belay.Sqlite.Claims.ApplicationLaws,
    .one `Belay.Sqlite.Claims.Assertions,
    .one `Belay.Sqlite.Claims.Catalog,
    .one `Belay.Sqlite.Claims.Commutation,
    .one `Belay.Sqlite.Claims.DerivedColumn,
    .one `Belay.Sqlite.Claims.DerivedColumnMigration,
    .one `Belay.Sqlite.Claims.DerivedColumnQueries,
    .one `Belay.Sqlite.Claims.DerivedColumnSchema,
    .one `Belay.Sqlite.Claims.DerivedColumnSuccess,
    .one `Belay.Sqlite.Claims.Determinism,
    .one `Belay.Sqlite.Claims.Equivalence,
    .one `Belay.Sqlite.Claims.Exclusion,
    .one `Belay.Sqlite.Claims.ExecutionBind,
    .one `Belay.Sqlite.Claims.ExecutionBranches,
    .one `Belay.Sqlite.Claims.ExecutionObservations,
    .one `Belay.Sqlite.Claims.ExecutionStep,
    .one `Belay.Sqlite.Claims.Frames,
    .one `Belay.Sqlite.Claims.FreshExecution,
    .one `Belay.Sqlite.Claims.FreshSuccess,
    .one `Belay.Sqlite.Claims.Grouping,
    .one `Belay.Sqlite.Claims.IndexFree,
    .one `Belay.Sqlite.Claims.InteractionLaws,
    .one `Belay.Sqlite.Claims.Migration,
    .one `Belay.Sqlite.Claims.MigrationApplication,
    .one `Belay.Sqlite.Claims.MigrationFrames,
    .one `Belay.Sqlite.Claims.MigrationSuccess,
    .one `Belay.Sqlite.Claims.Observations,
    .one `Belay.Sqlite.Claims.PermittedDecision,
    .one `Belay.Sqlite.Claims.ProgramSuccess,
    .one `Belay.Sqlite.Claims.Queries,
    .one `Belay.Sqlite.Claims.QueryLaws,
    .one `Belay.Sqlite.Claims.QueryShape,
    .one `Belay.Sqlite.Claims.ReadCertificate,
    .one `Belay.Sqlite.Claims.Reads,
    .one `Belay.Sqlite.Claims.ReplyChecks,
    .one `Belay.Sqlite.Claims.ResultSteps,
    .one `Belay.Sqlite.Claims.RunResults,
    .one `Belay.Sqlite.Claims.ScanCertificate,
    .one `Belay.Sqlite.Claims.ScanFilter,
    .one `Belay.Sqlite.Claims.ScanPlan,
    .one `Belay.Sqlite.Claims.ScopedAgreement,
    .one `Belay.Sqlite.Claims.ScopedRows,
    .one `Belay.Sqlite.Claims.ScriptSuccess,
    .one `Belay.Sqlite.Claims.SelectExecutionLaws,
    .one `Belay.Sqlite.Claims.SelectResults,
    .one `Belay.Sqlite.Claims.Send,
    .one `Belay.Sqlite.Claims.SendSuccess,
    .one `Belay.Sqlite.Claims.Specifications,
    .one `Belay.Sqlite.Claims.ViewBind,
    .one `Belay.Sqlite.Claims.ViewEquivalence,
    .one `Belay.Sqlite.Claims.ViewEquivalenceBind,
    .one `Belay.Sqlite.Claims.ViewMonad,
    .one `Belay.Sqlite.Claims.Views,
    .one `Belay.Sqlite.Claims.WeakestPrecondition,
    .one `Belay.Sqlite.Program.Application,
    .one `Belay.Sqlite.Program.Database,
    .one `Belay.Sqlite.Program.DatabaseDiagnostics,
    .one `Belay.Sqlite.Program.Display,
    .one `Belay.Sqlite.Program.Editor,
    .one `Belay.Sqlite.Program.EditorMetadata,
    .one `Belay.Sqlite.Program.EnvironmentLaws,
    .one `Belay.Sqlite.Program.FileScripts,
    .one `Belay.Sqlite.Program.Interaction,
    .one `Belay.Sqlite.Program.Monad,
    .one `Belay.Sqlite.Program.Names,
    .one `Belay.Sqlite.Program.Reply,
    .one `Belay.Sqlite.Program.RunLaws,
    .one `Belay.Sqlite.Program.Script,
    .one `Belay.Sqlite.Program.ScriptTerms,
    .one `Belay.Sqlite.Program.Session,
    .one `Belay.Sqlite.Program.StatementContexts,
    .one `Belay.Sqlite.Program.StatementDiagnostics,
    .one `Belay.Sqlite.Program.System,
    .one `Belay.Sqlite.ProofCost,
    .one `Belay.Sqlite.ProofCost.Reader,
    .one `Belay.Sqlite.ProofCost.Record,
    .one `Belay.Sqlite.ProofCost.Report,
    .one `Belay.Sqlite.ProofCost.Tracking,
    .one `Belay.Sqlite.Syntax.DocHeader,
    .one `Belay.Sqlite.Syntax.FileLayout,
    .one `Belay.Sqlite.Syntax.FileSource,
    .one `Belay.Sqlite.Syntax.LiteralForms,
    .one `Belay.Sqlite.Syntax.Literals,
    .one `Belay.Sqlite.Syntax.SourceRecord,
    .one `Belay.Sqlite.Tactics.Attributes,
    .one `Belay.Sqlite.Tactics.Auto,
    .one `Belay.Sqlite.Tactics.Commute,
    .one `Belay.Sqlite.Tactics.Run,
    .one `Belay.Sqlite.Tactics.RunRules,
    .one `Belay.Sqlite.Tactics.RunShape,
    .one `Belay.Sqlite.Tactics.SearchBudget,
    .one `Belay.Sqlite.Tactics.Select,
    .one `Belay.Sqlite.Tactics.SelectCatalog,
    .one `Belay.Sqlite.Tactics.SelectExecution,
    .one `Belay.Sqlite.Tactics.SelectRules,
    .one `Belay.Sqlite.Tactics.SelectSteps,
    .one `Belay.Sqlite.Tactics.Simplification]
  precompileModules := true

/-- The SQL-file checker (ADR 0017, S7), run as {lit}`lake exe belay-sql-check`. It is the only
module that imports Lake, so {lit}`import Belay` does not depend on the build system. It inspects
the compiled libraries of the package that runs it and builds none of them. -/
lean_exe «belay-sql-check» where
  root := `BelaySqlCheck
  supportInterpreter := true
