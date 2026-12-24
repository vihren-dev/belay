# M6 status

In progress. [Task](20261224-schema-evolution.task.md).
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md).
Base f9adb74e. ColumnChanges and DefinitionResolution resolve the ALTER.
CatalogChanges and StepSemantics run it. Rows imports snapshots.

## Frozen catalog

The infrastructure run exposed a stale expectation inherited from
M5. The clock-format-default-trigger case already agrees on the M5
base. Assert that result explicitly alongside the 39 agreements and
four remaining restrictions. The Nix frozen suite passed all 153 tests.
The resolution catalog also agrees on all 41 cases, including SQLite’s
prepare-time rejection of DEFAULT (a). The Nix model suite passed all
93 tests with the explicit phase assertion.
The pre-alias trigger fixture now converts only unaliased writes and
explicitly declines aliased statements. Nix surfaceClaims passed all
80 checks.

## Referenced parents

DROP COLUMN now compares SQLite's selected parent after the edit with
the old selection transported to the new column positions. The proof
covers movement on both sides of the same declaration. Nix suites
schemaChanges (48), harness (290) and modelExamples (28) passed,
including kernel proofs for both formerly excluded parent cases and
11 additional native scenarios. Generated ADD and import remain.

Independent review raised five documentation points. The corrected
proof sketches describe the exact parent-selection test, row projection
and assumptions. Nix test-pr passed with schemaChanges, modelExamples
and harness in scope. Frozen verdict results follow in the ADD change.
