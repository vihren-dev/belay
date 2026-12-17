# ADR 0036 generated names

Created 2026-12-17. Active. [Task](20261217-adr36-generated-names.task.md).
[ADR D6.2](../docs/adr/adr-0036-concept-modules-and-encapsulation.md).
[Exporter](../tools/export_declaration_fingerprints.lean).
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
