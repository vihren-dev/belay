# M5 status

In progress. [Task](20261224-expression-defaults.task.md).
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md).
Base 7552a149. CatalogData and TableDefinitions feed RowWrites.
ScriptRun selects clock evidence for resolved statements.

- Catalog and write preparation now carry resolved expressions while retaining
  the existing admission rules. Nix columnDefaults and nativeImport passed.
- Independent review found an outdated description of defaultValue.
  It now includes resolved expressions alongside clock defaults.

- The SQL grammar and resolver now admit closed scalar defaults.
  WriteReadinessLaws proves substitution and explicit precedence.
  Native import covers computed values, time and the UTC profile.
  Nix columnDefaults and nativeImport passed.
