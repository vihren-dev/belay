# Schema family status • 2026-12-24

Status: DONE. [Task](20261224-schema-family.task.md).
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
and the [size goal](../docs/development/lean-simplification-goal.md)
govern the changes. Baseline 87d1788f. The key boundaries are
Values, Catalog, Resolution, Query and Execution in the SQLite model,
and Program in the public library.

## Foundation verification

The schema family is complete. Public observation is the next change.
Review clarified the reserved names, test subjects and scope. Lake now
registers all three new modules. The Nix PR and full reports passed
(1,650 tests in 27 full suites), as did the 114 host Nix checks, 56
scheduled checks and locked verdict. The verdict records 5,883 agreements
and 2,043 unsupported cases across 62 corpora.

## Progress

The baseline stores catalog positions locally and distinguishes a
two-state initial source. Schema identity must remain independent
of both the position and the time of observation.

Values/Core/Schema separates slot, time and position. Catalog/Schemas
implements lookup, extension and local replacement. Catalog/SchemaLaws
proves lookup after mapping or replacement for every payload type.
Nix modelExamples and packages passed, including SchemaFamilyExamples
and the external package consumer. No existing theorem needed changes.

## Read pilot

Resolution/Select/SchemaRead binds FROM terms before placing the scope.
Query/Eval/SchemaRead gives the existing evaluator one operand per scan,
with the owning table's rows and indexes. This internal frame admits
repeated names and must never be published or used for name resolution.
Execution/Dispatch/SchemaRead shares statement evaluation. Program/Script
exposes Database.withTemp and Script.observeSchemas. All existing
single-image execution and two-state assertions retain their contract.

The new general table lookup law is TableRef.read_replace_other.
Six uses of field notation in five existing law modules needed explicit
function names on record literals. One more proof unfolds the extracted
join helper. An embedded Lean test in valid_atoms_theorems_test.py needed the same
notation repair. All eight propositions are unchanged.
SchemaReadExamples checks the exact cross-schema row, shadowing, qualified
failure and fallback. The SQLite comparison also uses different columns
in the two tables to catch a mistaken binding even if row counts agree.

## Forecast for the remaining model work

| Scope | Previous days | Revised days | Reason |
|---|---:|---:|---|
| Resolution and ordinary SQL | 5–8 | 7–10 | Scope and query-body resolution are reusable. Owner identity must still travel through nested reads, name traces, views, metadata, foreign keys and writes. |
| Triggers and schema changes | 6–10 | 6–10 | The pilot gives no direct evidence about nested effects, ordering or rebinding. |
| System execution | 4–7 | 5–8 | State generalization was local. Errors, pending outcomes, ordered access and publication still assume one image. |

Allow 18–28 engineer-days for these model changes. Revisit this range
after an INSERT SELECT between slots, including a constraint error.
That exercises statement outcomes and preservation in a way that a
read-only observation cannot. A changed schema may also change name
resolution, even if a previously bound table in another slot is unchanged.

## Verification of the read pilot

Registered the new modules with Lake, used the public Model.Exec entry
point in the frontend and separated the current-schema diagnostic from
the initial-database restriction. A failed scan names its FROM ordinal.
The ordinary runner rejects both qualifiers in the surface test.

The Nix reports passed for the PR selection (model, modelExamples,
packages, queries, surfaceAssertions and surfaceClaims plus the standard
suites), full selection (1,655 tests in 27 suites), host Nix checks
(114), scheduled checks (56) and locked verdict. Both revisions have
the same counts in each of 62 corpora, with 5,883 agreements and 2,043
unsupported cases. This pilot adds no new claim of SQL coverage.

Two synchronous proof-body measurements with one thread against the
Nix surface gave identical internal heartbeat counts. The qualified
pair took 247,359. The same proof pattern on a MAIN-only script reading
t and other and checking its list of outputs took 308,573. The latter
includes script execution. These examples show feasibility. They do
not estimate throughput or general proof costs.
