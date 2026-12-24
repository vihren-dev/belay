# Schema family status • 2026-12-24

Status: OPEN. [Task](20261224-schema-family.task.md).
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
