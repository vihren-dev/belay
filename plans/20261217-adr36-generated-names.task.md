# Stable fingerprints for relocated declarations

Created 2026-12-17. DONE. Owner decision 16 in [ADR 0036 D6.2](../docs/adr/adr-0036-concept-modules-and-encapsulation.md).

The original Nix preservation check failed on the pending relocation. It reported changed hashes
for Affinity.noConfusion and 19 related rules, plus removed and added macro
handlers for bytes! and name! after moving their source modules.

The same compiled inventory must compare equal after a module move that changes
only compiler-generated universe names or the module component of generated
macro handlers. Preserve the correspondence between universe parameters and
their uses in types and computations. Keep parser identity, handler multiplicity,
authored names, constructor signatures, visibility, axiom dependencies and
proof-erased computations observable. Fail on ambiguous normalized identities.

Compiled Lean fixtures in the declaration fingerprint suite must exercise moves,
a change in universe use, a changed macro expansion and a renamed declaration.
The Nix exporter must reproduce the original parent digest with the old tool
and compare the unchanged Bags parent and the pending Certificates and Values
move with the same revised exporter and empty exception lists.

The exporter in tools/export_declaration_fingerprints.lean sees elaborated
names and imported compiler metadata. Lean embeds the defining module in some
fresh universe parameters and in the names of macro handlers. Only the
generated parts may vary. Historical manifests belong to their original exporter.
