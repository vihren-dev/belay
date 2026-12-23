# Updates with stable subqueries

DONE.

[Task](20261223-stable-updates.task.md). Base 37c3569f. See ADR 0018
and ADR 0036. InsertQueries checks reads before RowWrites resolves the
assignments. QueryBody and Resolved expose the bound expression reads.

StableSelfReads checks the resolved assignment positions and the one
query read by IN. A failed check keeps the original restriction and
trace. The guard excludes changes of key, trigger bodies, triggers on the
target, affected foreign keys and order-sensitive reads.

StableReadLaws proves equality of Query.results for the same scan order
when erasing one changed position from the paired rows makes them equal.
The outer cells stay fixed. LiteralData.assign_coverage and
assign_rowid_of_unmoved already cover unassigned ordinary cells and
unmoved rowids. This is a result law, not an execution-order theorem.

The Nix queries report passed all 115 tests. The native regression uses
the rows of update-10.10, checks both updates and reads of update-11.1
and update-11.2, and rejects an incorrect result. Ten cases check the
restriction boundary.

Review identified missing restrictions in the subset guide and a gap in
correlation coverage. Listed the excluded clauses and added a native
correlated membership case and a refusal that reads the modified inner
column beside the outer ID.

The reviewed version passed the nine Nix PR reports, including all
117 queries, and the locked verdict. The package check timed out
during concurrent builds and passed in isolation with the same limit.
