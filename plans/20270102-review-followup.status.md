# SQLite review follow-up · 2027-01-02

[Task](20270102-review-followup.task.md) · Base P6 at 728bfd7e.
DONE. The review covers the published dependency and migration
stacks. Keep the two follow-ups independent and retain their original
review records and disposition.

## Checked execution and proof scope · qwkqxrnv

The implementation at BelaySqlite.Execution enumerates every resolved
statement and effect. A new constructor now requires a dispatch or
delivery decision. The gap for a restricted node includes the statement
index, the child path and the existing SQL guidance. Other unsupported
reads and writes name their statement and suggest a next action.
Write.alternatives uses the same diagnostic as source selection.
The permitted branches, replies and state transitions are unchanged.

The installed Execution client checks non-SELECT parameter slots,
subqueries, RETURNING, DDL, triggers, idle and active setting changes,
and a preparation failure during a transaction. It checks both the
extension diagnostic and the restriction message. The proof descriptions
state their hypotheses. Updates to the ADRs and review notes identify
the owners after extraction and separate the full replay set from S22.

## Temporary imports

The SQLite production specification keeps old import paths while needed.
The inventory below counts direct import statements in tracked Lean files
in packages and tests on P6. Each path is relative to Belay.Sqlite.Model.
The reference needs its laws and executable roots until retirement.
In P8 retarget surviving clients, verify their imports, then remove the
forwarders with the reference. The installed evaluator imports none of them.

| Module | Ordinary and public | Import all | Total | Example caller |
|---|---:|---:|---:|---|
| Mutation.Ddl.CatalogChanges | 17 | 15 | 32 | AddColumnLaws |
| Mutation.Ddl.SequenceChanges | 3 | 1 | 4 | SequenceChangeLaws |
| Mutation.ForeignKeys.ForeignKeyRows | 8 | 7 | 15 | Exec |
| Mutation.ForeignKeys.ForeignKeyState | 9 | 18 | 27 | Exec |
| Mutation.Triggers.TriggerRun | 7 | 5 | 12 | Exec |
| Mutation.Writes.AutomaticKeys | 5 | 2 | 7 | SequenceChanges |
| Mutation.Writes.LiteralDomain | 40 | 27 | 67 | SchemaTriggerLaws |
| Mutation.Writes.RowEngine | 6 | 5 | 11 | Exec |
| Mutation.Writes.RowMutation | 11 | 7 | 18 | Exec |
| Mutation.Writes.UpsertExecution | 15 | 14 | 29 | Exec |
| Query.Calm.PragmaRun | 6 | 7 | 13 | IntegrityCheckLaws |
| Query.Calm.RowChecks | 6 | 4 | 10 | IntegrityCheckLaws |
| Query.Eval.CompoundExecution | 38 | 28 | 66 | ExpressionAdmission |
| Query.Eval.NestedQuery | 39 | 32 | 71 | ExpressionAdmission |
| Query.Eval.QueryEvaluation | 76 | 62 | 138 | ExpressionAdmission |
| Query.Eval.QueryOperations | 68 | 54 | 122 | ExpressionAdmission |
| Query.Eval.QueryOutputs | 54 | 52 | 106 | ExpressionAdmission |
| Query.Eval.SchemaRead | 2 | 1 | 3 | SchemaReadLaws |

## Review coverage

The six initial reviews of #665 through #670 cover 32 findings. The
stack addresses 30. The two R4 findings remain open until the callers
above move off the old paths. The original reports and individual
decisions are in reviews. The six additional documentation comments
on the read, write and ranking extracts are covered here too. Both
ranking comments concern the same module. This work keeps the
Foundations dependency at the revision used by P6.

## Focused Nix checks

The installed package suite passed all 18 cases. The migration suite
passed all eight. Public documentation covered all 8,846 authored
items.
The 38 theorem dependency checks, unreachedModelLaws and the documentation suite passed.

## Independent review · lllvozkv

Claude reviewed 089b2372 against P6 and found no must issues. The one
suggestion corrected the inventory. The first count omitted 341
`import all` statements. The table now includes them. At both revisions
the seven read modules have 526 imports. The eleven write modules,
including SchemaRead, have 225. The total is 751 import statements.
The latest R4 records supersede the first counts.
