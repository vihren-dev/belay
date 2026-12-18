# ADR 0036 Phase 3a PR 8. Codec and VerifierConformance status

Created 2026-12-18. IN PROGRESS.

See the [task](20261218-adr36-phase3a-codec.task.md),
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D2 through D6 and the [Execution baseline](20261218-adr36-phase3a-execution.status.md).

## Progress

The existing Codec library has five roots under Frontend/Codecs,
Queries/Preparation and Values/Json. The two ExecutionMessages
modules live under Schema/Rows and Frontend/Embedding. Model.lean
currently imports Schema.Rows.ExecutionMessages, which depends on
Execution.Claims.FailingConstraintLaws. The message API belongs
in Codec, outside the classifier's executable dependencies.
Model.Exec needs a public facade over the ten executable concepts.

VerifierConformance has six pairs of leaf modules with identical
basenames. Keep the main Classify, Json, Native, Predict, PredictTables
and RunPass names. The clock, script, column, preparation and foreign
key helpers need distinct filenames while retaining their declaration
names. ConformanceRunner, the package facade, generated Lean imports
in Python tests and the Trace source identity fixture use nested paths.

The compiled dependency exporter already records kernel kinds,
instance membership, private names, source selections and type and
body references. The existing unreached_model_laws.py diagnostic
uses broader roots than D4.2 allows. A dedicated check can consume
the cached theoremDependencies graph with fixtures for both kinds
of instances. The separate model_run_imports_test.py import check
needs to cover the full model prefix.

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

The [manifest](adr36-phase3a-codec-preservation.json) uses the tip
of Execution at `1b70bf15`. The Nix declaration comparison preserved
all 15,227 inherited declarations. Nine new equations and execution
laws bring the total to 15,236. No declarations moved to examples
or became hidden.

The Nix documentation inventory checked all 7,762 authored entries.
The theorem dependency report loaded all 1,807 selected modules.
All 61 Nix tests in the theorem dependency suite passed, including
the compiled classifier checks and declaration fingerprint fixtures.
