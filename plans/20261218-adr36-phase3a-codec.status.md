# ADR 0036 Phase 3a PR 8. Codec and VerifierConformance status

Created 2026-12-18. DONE.

See the [task](20261218-adr36-phase3a-codec.task.md),
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D2 through D6 and the [Execution baseline](20261218-adr36-phase3a-execution.status.md).

## Execution baseline

Before this PR, the Codec library had five roots under Frontend/Codecs,
Queries/Preparation and Values/Json. Model.lean imported the execution
messages through Schema.Rows.ExecutionMessages. That module depended
on Execution.Claims.FailingConstraintLaws.

Six pairs of conformance modules shared filenames. The flat package
retains the Classify, Json, Native, Predict, PredictTables and RunPass
names. Their helper modules have distinct filenames. The declarations
retain their original names.

The previous diagnostic used more starting declarations than D4.2
allows. The classifier check now reads the compiled dependency report
and starts from source definitions in the Model.Exec import closure.

## Package boundaries

The model now has four Lake roots. The codec uses execution
computations to construct messages. Execution.Exec exports
FailingConstraints so messages need no law imports. The flat
conformance library exports the halting pass proofs in PassLaws
and continuing pass proofs in RunPassLaws. Public equations for
running scripts and a relation between step handlers let the
proofs use the model without unfolding hidden model definitions.

A first compiled dependency check detected four standalone
certificate search proofs in Model.Exec. They now live in
Certificates.SearchLaws. The found-certificate proof for a query
imports that module. The search computation remains in Exec.
The documentation inventory now checks all four entrypoints,
including the preparation error JSON instance in Codec.

## Integration checks

Lake shake pruned the transport and conformance imports. The model
and harness use their public facades across package boundaries.
The application now imports the Lean command, tactic and synthetic
metavariable APIs it uses directly. Model examples, surface tests
and generated conformance proofs use the public roots.

The compiler fixtures check transitive private proofs, generated
projections, both kinds of instances and a proof reached only by
the harness. The compiled audit runs on the theoremDependencies
report in the Nix test suite. No cycle exemptions remain for the
model or the conformance library.

The trace, output and failed-catalog kernel tests passed. The
archived version 4 regression term predates the Identifier API.
The current runner decoded the recorded case with the version 5
transport fields. The generated proof passed the kernel and axiom
check. The original archived term and record remain unchanged.

## Native loading

The single Codec root initially made Lake treat its shared library
as a plugin. Lake loaded it after the precompiled surface, so loading
the SQL file checker failed on the missing native ToExpr instance for
Value. An explicit import in the checker reproduced the same error.
The model lakefile now gives the native library a distinct name.
Lake loads it between the model and the surface. The Lean root and
Lake target remain Belay.Sqlite.Model.Codec.

The local belay-sql-check build and surface sampling test passed.
The sampling test loads the shared libraries with the fixture setup
and replays the generated SQL in SQLite.

## Preservation against Execution

The [manifest](https://github.com/vihren-dev/belay/blob/3291cbcee0e95bd4c39f6ba1cdfa282d5e5216bf/plans/adr36-phase3a-codec-preservation.json) uses the tip
of Execution at `1b70bf15`. The Nix declaration comparison preserved
all 15,227 inherited declarations. Nine new equations and execution
laws bring the total to 15,236. No declarations moved to examples
or became hidden.

The Nix documentation inventory checked all 7,762 authored entries.
The theorem dependency report loaded all 1,807 selected modules.
All 62 Nix tests in the theorem dependency suite passed, including
the compiled classifier checks and declaration fingerprint fixtures.

## PR review

The review of all three commits against Execution returned eight
recommendations. All eight are marked fixed. The format guide and
package READMEs now use the current paths. This record identifies
the original layout as the baseline. The executable root describes
its general use. The counter and JSON function modules explain why
the instances belong outside the core model.

Classifier errors now identify the input to check or where to move
a standalone proof. The tests cover missing dependency records,
an empty executable graph and the proof's display name. The changes
leave the reachability rules and SQL semantics intact.

The installed-package consumer now imports Model.Codec. This test
builds its own Lean source outside the example package. It previously
named the internal resolution codec directly.

## Fixture paths

The first full Nix test run stopped on an incomplete source copy in
the model fault-injection fixture. Before flattening, the name Native
selected both Schema/Columns/Native and Tooling/Conformance/Native.
The fixture now names ColumnNative too, so both files are selected as
before. The missing columnHidden was a compilation error in the
temporary fixture. The injected change and production code are unchanged.

The Nix model suite passed all 93 tests with the corrected paths,
including the fixture and the locked-snapshot harness check.

## Completion

The full rerun passed 608 source tests and 55 subtests. The 26 Nix
suites reported 1,625 tests with no errors, failures or skips.
The frozen verdict passed across 62 corpora with 5,824 agreements,
2,102 unsupported cases and no disagreements. The 56 scheduled checks
and 103 host Nix tests passed. No optional mutation audit ran.
