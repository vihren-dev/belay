# SQLite connection schemas • 2026-12-24

Status: DONE. [Task](20261224-connection-schemas.task.md) and
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md).
The [read pilot](20261224-schema-family.status.md) ends at a579d4df.

Relevant SQLite model boundaries are Forms/Syntax, Catalog/Schemas,
Resolution/Select and Resolution/Write, Query/Eval, Mutation, Execution/State
and Execution/Dispatch. The text grammar, codecs and Program/Script carry
the written statement and the public result.

## Progress

The pilot routes a single read through a transient scan frame. Writes
need separate target resolution and source selection. A local position
alone is insufficient to identify an object.

### Ordinary SQL

Queries bind a source to a schema and local position. The evaluator
uses a transient scan frame for inputs. Publication uses the original
target position in its own schema. Scripts and programs can carry the
returned connection across calls, including a rollback involving both
images. The first slice refuses TEMP trigger installation until those
bindings are tracked.

New examples exercise a backup, a partial FAIL, schema-local foreign keys,
persistent and TEMP views, and independent initial and current sources.
Keep single-image statement equations for callers proving unqualified
queries. Nix test-full, test-nix and test-scheduled-checks passed.
The verdict report records 5,884 agreements, 2,042 unsupported cases
and zero disagreements.

## Private triggers

Track active bindings and firing order separately from catalog order.
Nested writes use the firing connection's images, including changes
made by earlier steps. Rollback, FAIL and ALTER tests exercise both
schemas. The rename example compares the stored trigger with a directly
authored one because executing nested writes with subqueries remains
outside the row engine's profile. The expansion examples ask the kernel to
refute the exact equality that commutation would imply. Both counter
examples passed in surfaceClaims with the original timeouts.

Nix test-full, test-nix and test-scheduled-checks passed.
The verdict report records 5,884 agreements, 2,042 unsupported cases
and zero disagreements.

## Several connections and preparation

Each handle now has its own schema family and saved statements. The
journal decides contention before executing a program. Only MAIN can
enter the file store. An unlocked peer refreshes both visible and saved
MAIN while retaining its private transaction. The new session examples
exercise cold preparation, cached bindings, legacy expiration, schema
changes and blocked commits.

A native 3.51.0 probe found that a failed implicit commit credits
completed trigger subprograms to total_changes even when neither table
keeps the write. The retry example checks a final count of three.
The direct session projection theorem reads every successful alternative
back from its handle, including settings and counters. A separate theorem
checks the exact failure state after a failed prepare.
Nix test-full, test-nix and test-scheduled-checks passed.
The verdict report records 5,884 agreements, 2,042 unsupported cases
and zero disagreements.
