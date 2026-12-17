# Generated registration names

Created 2026-12-17. IN PROGRESS.

[Task](20261217-adr36-registration-names.task.md) and
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D6.2 and decision 16 apply. The exporter is
`tools/export_declaration_fingerprints.lean`. Compiled fixtures live
in `tests/test_generated_fingerprints.py`.

- 2026-12-17. The owner approved the narrow extension for generated
  registrations. Moving TracedAttr changes eight names. Four
  initializers pass an extension name to registerSimpAttr or
  registerSimprocAttr. The comparison must preserve the other inputs.
