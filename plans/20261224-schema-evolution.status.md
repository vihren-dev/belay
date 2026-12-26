# M6 status

DONE. [Task](20261224-schema-evolution.task.md).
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

## Generated additions

The locked verdict on the parent drop change has 5,866 agreements,
2,060 unsupported entries and no disagreements.

ADD now resolves the CREATE expression domain and extends each row
with affinity. Execution checks scan order, preserves the first error
and exposes the output names of SQLite's generated checks on failure.
Row functions generalize the extension proofs. The original constant
admission theorem remains a specialization, checked by the unchanged
external consumer. Native import reconstructs virtual cells and
validates stored cells against the same evaluator.

Nix columnDefaults (27), modelExamples (28), nativeImport (1) and
harness (289) passed. This includes 20 differential ADD cases and
file and byte import, stale stored data rejection and subsequent writes.

Independent review prompted precise statements of the AddedCell
conditions and catalog projection. The resolver now carries each
generation expression with its storage mode so it cannot report a
default restriction for inconsistent generation metadata. All four
focused Nix suites passed again with the same counts. Public
documentation passed. scc measured 340 code lines in ColumnChanges.

## Final verification

Moved the ordinary-default witness into RowLocalInvariantLaws. This
keeps resolver proof machinery outside the structural model. All seven
Nix package checks passed, including the neutral consumer. Coverage
now observes the two branches of the generated check in step.

Nix test-pr passed with columnDefaults, modelExamples, nativeImport
and harness in scope. The locked verdict passed with 5,883 agreements,
2,043 unsupported entries and zero disagreements. All 17 changes from
the parent-drop verdict are new agreements. The three alter3 cases
appear in five corpora and add-rejected-stored appears in two.

The external foreign-key example obtains the NULL cell from the source
of each actual row and proves that the new key has a NULL component.
It no longer assumes a single value for the whole table. The Nix
surface suite passed all 242 checks.

The normalized-field fixture unfolds the generalized extension to
prove that the target still has rows. Nix surfaceClaims passed all
80 checks. A separate editor cancellation check once read an empty
timestamp before the writer finished. The unchanged surfaceAutomation
suite passed all 42 checks on rerun.
