# M6 status

In progress. [Task](20261224-schema-evolution.task.md).
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md).
Base f9adb74e. ColumnChanges and DefinitionResolution resolve the ALTER.
CatalogChanges and StepSemantics run it. Rows imports snapshots.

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
