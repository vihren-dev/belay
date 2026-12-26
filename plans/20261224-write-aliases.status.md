# SQLite write aliases

In progress. The alias change covers update-11.3. The next change covers update-11.4.

[Task](20261224-write-aliases.task.md). Base 44403480. ADR 0036.
Grammar/Writes and Forms/Syntax carry AS into Resolution/Write.
The alias affects ordinary expressions and the outer scope of subqueries.

The syntax codec omits an absent alias. RowWrites records the declaration
at child 5 for UPDATE or 4 for DELETE. The expression scope carries the
alias and catalog position together. RETURNING uses the original table.
The unaliased backfill theorem stays specific to its original SQL form.
The syntax and conformance cases belong to the Nix queries report.

The alias change passed all ten Nix PR reports and the locked verdict,
including 145 queries, 31 surface checks and 28 model examples.

Review asked for direct links to the two earlier tasks and a check of
schema hints. CounterexampleInference now requires the physical table t
to get column id from a read of x.id in a DELETE on t AS x.
