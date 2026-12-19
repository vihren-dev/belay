# ADR 0036 generated names

Created 2026-12-17. DONE. [Task](20261217-adr36-generated-names.task.md).
[ADR D6.2](../docs/adr/adr-0036-concept-modules-and-encapsulation.md).
[Exporter](https://github.com/vihren-dev/belay/blob/3291cbcee0e95bd4c39f6ba1cdfa282d5e5216bf/tools/export_declaration_fingerprints.lean).
[Relocation](20261211-adr36-phase3a-certificates-values.status.md).

- 2026-12-17. Isolated the pending relocation in change vtmpoups.
  Started the parent Nix fingerprint build with the original exporter.
  Planned checks include compiled fixtures and the Nix declaration preservation check.
- 2026-12-17. Addressed the four findings on 135b28ef. The exporter now
  replaces hygienic universe parameters by position and checks registered
  macro handlers against the compiler's auxiliary name format. It preserves
  the parser key, namespace and ordinal and rejects ambiguous handlers.
  The compiled checks in tests/test_generated_fingerprints.py exercise moves,
  changed definitions and a collision. The original, revised and relocated
  Nix inventories are building.
- 2026-12-17. Addressed both review findings on a3005df3. The collision
  diagnostic identifies both owners and explains how to group the rules.
  The fixture checks both names. The level normalization comment now explains
  why the exporter uses the original binding position.
- 2026-12-17. Clarified the advice for a conflict with an existing
  declaration in b366af49. Changing the namespace avoids a generated name
  collision without asking the reader to rename compiler output.
- 2026-12-17. Claude reviewed f3536ddc with no findings. The Nix
  theoremDependencies test suite passed 50 tests on a3005df3. The compiled
  inventory checks below use the final exporter at f3536ddc.

## Nix preservation evidence

Each output contains 14,749 distinct declaration names. The original exporter
reproduced the digest of the Bags revision 0856ef30. On unchanged sources,
the new exporter changed the hashes of 92 generated noConfusion and
noConfusionType rules and the names of two macro handlers. The handlers kept
all other fields. All other rows stayed identical. This comparison covers all
enums, including the ten whose rules differed in the original relocation.

| Inventory | Nix store output |
| --- | --- |
| Original parent | `/nix/store/29i3qqd93r6ivzj518y7drcbafkxg25d-belay-declaration-fingerprints` |
| Revised parent | `/nix/store/ppgv6z2v4rkikkx0gddq1g0dl2hla5lx-belay-declaration-fingerprints` |
| Revised relocation | `/nix/store/rgi16c7bd0caibmpkbyxnh1y1mig3m2i-belay-declaration-fingerprints` |

The revised parent and relocation match row for row. Both have digest
`05feb829e0e623eba0b4a8d8493952aa3203d527c9930a186fac249c306116a0`.
The Nix preservation result with empty exception lists is
`/nix/store/7af227ais1z143q41mqkmh7vrh7sbapn-belay-declaration-preservation`.

- 2026-12-17. The final reviewed inventory still matches the parent byte
  for byte. All 50 theorem dependency tests passed in the full Nix run.
  The [relocation record](20261211-adr36-phase3a-certificates-values.status.md)
  lists the final Nix outputs and regression results.
