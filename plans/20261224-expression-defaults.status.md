# M5 status

DONE. [Task](20261224-expression-defaults.task.md).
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
- Review made the ADD COLUMN expression cases exhaustive and added
  checks for casts, signs, arithmetic and signed literals. A nonboolean
  identifier now gives a restriction in literalDefault. The
  storage and readback fixtures now use the same string form. The grammar
  already maps a bare default name to a string. The substitution theorem
  states its index bound and empty-row evaluation explicitly.
- The conformance cases now require agreement on four recorded clocks,
  a trigger readback and the populated ADD COLUMN error. The restriction
  example uses randomblob. Nix harness and sample passed.
- Follow-up review clarified the index bound, the SQLite constant rule,
  the model restrictions and the two conformance test descriptions.
  Nix columnDefaults, nativeImport, harness and sample passed again.

- The recording entry point checks empty UPDATE targets. SystemLaws proves
  equality of complete system steps for every replacement clock.
  ClockExamples checks the target before and after the first row arrives.
  Nix modelExamples passed.
- Review clarified the theorem statement with checked references to
  canOmitClock, runRecorded and run.

- INSERT SELECT uses Query.productions_empty and the same complete-step
  theorem. A plain empty scan, a populated scan and an aggregate exercise
  the boundary. Nix modelExamples passed.
- The final independent review found no issues. All four PRs passed
  the Nix PR suites and the locked verdict. The last revision also
  passed columnDefaults, nativeImport and modelExamples. The frozen
  claims and the judge stay unchanged.
