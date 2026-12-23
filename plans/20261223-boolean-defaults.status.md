# Negated boolean defaults

DONE. [Task](20261223-boolean-defaults.task.md). Base f23fe1ff.
The grammar in Columns, catalog in CatalogData and resolution in
TableDefinitions distinguish the default form from its insertion value.
SQLite's ADD COLUMN checks the form even for a deterministic expression.

The catalog stores the boolean operand. INSERT and SET DEFAULT apply
negation before affinity. ADD COLUMN uses nonConstantDefault to reject
the expression on existing rows. Replay restores its parentheses.

Nix reports passed for columnDefaults (26 tests), nativeImport (one
consumer) and surfaceAutomation (42 tests). These cover both values,
ALTER TABLE, catalog spelling, omitted and explicit cells, text affinity
and the schema claims.

Review added native comparison of ON DELETE SET DEFAULT and a check
that an imported negated boolean requires no clock even though SQLite
refuses it on a populated table during ADD COLUMN.

The Nix PR suite passed with columnDefaults, schemaChanges (47 tests,
including the negated boolean foreign-key action), nativeImport and
surfaceAutomation. The frozen Verdict passed.
