# SQLite write aliases

DONE.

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

StableSelfReads admits EXISTS as the entire UPDATE filter with one simple
projection. The guard checks the inner cells at the offset after the outer
row. Query.stableUpdateRead_unchanged proves the same scan result for IN
and EXISTS when paired rows agree after erasing one changed source cell.
It requires a fixed outer row and row-independent subquery answers. It
does not state that SQLite uses a particular scan order.

The native regression adds update-11.4. The restriction checks cover
a changed source column, LIMIT and a self-referencing DELETE.

Review asked for the exact filter boundary. The subset guide now says
that the IN or EXISTS test must occupy the whole WHERE clause.

The complete change passed the ten Nix PR reports and locked verdict.
The queries report has 148 passes. Both reports for schema inference
and theorem dependencies passed.
