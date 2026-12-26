# SQLite write aliases

In progress. The alias change covers update-11.3. The next change covers update-11.4.

Top-level UPDATE and DELETE accept AS. The alias hides the physical name in
expressions, including correlated subqueries. RETURNING sees the original
table. Assignment destinations stay unqualified. Catalog identity, error
locations and dependency checks survive resolution. Trigger syntax is unchanged.

SQLite 3.51 update-11.3 and update-11.4 must give (1,16),(2,9) then
(1,16),(2,10). Cover wherelimit-0.4 and 0.5.1–2, shadowing, qualified
RETURNING and invalid aliases with the native oracle. Check both scope
construction paths in StatementResolve and RowWrites. Keep the existing
self-read restrictions except for a simple EXISTS on unchanged inputs.
Prove the result stability in Query/Eval. Follow ADR 0036 for module boundaries.
See the [stable reads](20261223-stable-updates.task.md) and
[count assignments](20261223-count-updates.task.md) tasks for existing cases.
