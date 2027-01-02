# P5 · Standalone reads · 2027-01-02

[Task](20270102-sqlite-reads.task.md). In progress on P4 at f5eb196f.
The production SQLite specification, Contracts, Acceptance and the
scope register specify the boundary. Relevant owners include the
domain resolver, BelaySqlite.Execution and Meaning, the reference
Query operators and the optional SqliteMigration comparisons.

## Scope and ownership

* M06–M08 with M09 and M10 dependencies. A single prepared SELECT
  uses the live database, parameter values, known counters and supplied
  time of its session. The standalone library exposes
  [Read.evaluate](../packages/belay-sqlite/BelaySqlite/Read.lean)
  as an extension. No production predictor or public host switches.
* The [shared domain](../packages/belay-sqlite-domain/BelaySqliteDomain/Read.lean)
  owns the existing source, expression, aggregate and compound operators,
  stable ranking and local certainty tests. Both engines consume these
  definitions. Old import locations forward to their sole owner for
  the comparison period. Path-only changes to the source inventory
  follow the declarations. No mutation campaign or judge change.

## Extraction

The focused Nix checks for installed packages, model examples,
migration, documentation, public documentation, theorem dependencies
and unreached model laws passed with this shared domain. Existing query
laws still compile against their original declaration names. The
permanent reader and comparison guarantees are the next review unit.
