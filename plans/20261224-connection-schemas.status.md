# SQLite connection schemas • 2026-12-24

Status: OPEN. [Task](20261224-connection-schemas.task.md) and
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
