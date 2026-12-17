# ADR 0036. Generated registration names

Created 2026-12-17. IN PROGRESS.

## Outcome

Moving TracedAttr into Resolution changes eight generated names and
fails the preservation comparison. On 2026-12-17 the owner approved
extending decision 16 to account for those module moves.

Moving a Lean simp attribute between modules preserves the fingerprints
of its simp and simproc extensions and their initialization functions.
Decision 16 permits a change to the owning module in those generated
names. Each initializer also passes its extension name as a Lean name
value. The exporter treats only that argument as the extension identity.

The comparison keeps namespace, scope numbers, registration kind,
attribute, description and every other computation. Authored names,
strings and arbitrary Lean name literals keep their original meaning.
Ambiguous identities fail with a diagnostic. No inventory row disappears.

## Verification

Compiled fixtures exercise a module move, a change to the registration,
unrelated name literals and collisions. Existing generated universe and
macro tests still pass. Compare the parent inventory under both exporters
and use the revised exporter on both sides of the Resolution move.
The Nix preservation gate checks the complete stack at the PR boundary.
