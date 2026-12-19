# Generated registration names

Created 2026-12-17. DONE.

[Task](20261217-adr36-registration-names.task.md) and
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D6.2 and decision 16 apply. The exporter is
`tools/export_declaration_fingerprints.lean`. Compiled fixtures live
in `tests/test_generated_fingerprints.py`.

- 2026-12-17. The owner approved the narrow extension for generated
  registrations. Moving TracedAttr changes eight names. Four
  initializers pass an extension name to registerSimpAttr or
  registerSimprocAttr. The comparison must preserve the other inputs.
- 2026-12-17. The exporter checks the link in Lean's initializer table,
  the owner and generated name shapes, the registration function and
  arity and the exact extension name literal. Only a matching call
  gets a stable final argument. The compiled tests cover relocation,
  name and description changes, an unrelated literal and an occupied
  identity. The task now records the original failure and approval.

## PR 556 parent under the revised comparison

Both Nix inventories contain 14,753 distinct names. The original output
`/nix/store/4jw3b2lcvspzagx9jyd469k9kbx0dbjv-belay-declaration-fingerprints`
and the revised output
`/nix/store/1ka0gnk1mwivim1lg0fgrj2kmc2cgxgx-belay-declaration-fingerprints`
agree exactly on 14,737 rows. The remaining 16 names belong to
TracedAttr, StatementAttr and StepRuleAttr. Only the eight initializer
rows also change their computation hashes. The revised parent digest is
`823742fd6cc9a766b3eb89ba0743202553dee3708710b47d08f90fb9114ee9c0`.
- 2026-12-17. Review follow-up. The occupied-name diagnostic suggests
  a new name or namespace. A second collision fixture uses two compiled
  modules with distinct attribute names and the same generated identity.
  Both owners must appear in the error. The updated exporter reproduces
  the revised parent digest in
  `/nix/store/d5s6dznz0l9ywyjin6a1qfk38byymbiz-belay-declaration-fingerprints`.
- 2026-12-17. The collision diagnostic now recommends distinct
  namespaces. The compiled ambiguity test covers the case where
  the two attributes already have different names. The exporter
  also retains private matcher equations for the Resolution
  [visibility check](20261217-adr36-phase3a-resolution.status.md).
  The parent inventory at
  `/nix/store/53dykmv88g1pjhkqbdrmjrzvhh8a117b-belay-declaration-fingerprints`
  is byte-identical to the previous revised parent. The full Nix
  comparison of the moved declarations remains part of PR 4.
- 2026-12-17. DONE. The Nix preservation check passed for the Resolution
  move of TracedAttr and StatementAttr. The [manifest](https://github.com/vihren-dev/belay/blob/3291cbcee0e95bd4c39f6ba1cdfa282d5e5216bf/plans/adr36-phase3a-resolution-preservation.json)
  has no exceptions for registrations or their initializers. The complete
  model and example inventory accounts for every parent row. The
  [Resolution status](20261217-adr36-phase3a-resolution.status.md)
  records the Nix outputs and the unrelated visibility and proof changes.
