# SQLite CREATE TABLE AS SELECT for ADR 0037

Concrete copies are in review. Symbolic session replay remains in development.

This is the SQLite materialization contract for N6. It depends on
[ordinary and flexible storage](adr37-ctas-storage.md), the N4 producer
and the schema journal. SQLite 3.51.0 is the reference.

## Preparation

Represent CREATE TABLE AS SELECT separately from a column declaration.
Keep the qualified target, TEMP spelling, IF NOT EXISTS, source query
and nested queries. Preserve parameter numbers, source positions and
expression spelling through translation and the codec. Use the existing
public script, session, and prepared statement APIs.

Check grammar even for a no-op. Check the target against MAIN, TEMP and
attached names before looking up source names. Preserve the errors and
no-op distinctions for existing tables, views, indexes and reserved
names. A successful no-op need not model evaluation of its source.
Resolve reads against the catalogs before creation, including shadowing,
self references and nested queries. Preserve the opening of TEMP when
preparation fails after the target is opened. Recompute the read and
write dependencies on re-preparation.

## Columns

Infer the schema even when the query returns no rows. Use resolved
column spelling, written aliases and exact expression text. Use the
leftmost term for compound result names. Disambiguate duplicates with
SQLite's deterministic suffixes. Report incomplete coverage when SQLite
draws a random suffix. Check case, existing suffixes, quoted names,
COLLATE, stars, VALUES, constants and empty aliases.

Map INTEGER, TEXT, REAL and NUMERIC affinities to INT, TEXT, REAL and
NUM. BLOB and absent affinity give no declared type. Apply SQLite's
compound affinity rules, retaining a separate flexible numeric write
policy only during initial population. Build fresh plain columns with
BINARY comparison and no constraints, generators or defaults. Produce
SQLite's canonical schema SQL including identifier escaping, type
spelling and line wrapping. General sqlite_schema queries are separate.

## Population and evidence

Use one query production per execution. Apply ordering constraints,
ties and slicing before assigning consecutive rowids starting at one.
Publish the ordinary table atomically on success. A runtime fault
cannot leak a partial table. Preserve transaction state, schema journal
behavior, counters, clock and binding semantics. A unique completion
reply can lead to distinct future states. Preserve each supported
successor and the coverage of the remaining executions.

Compare small cases exhaustively with concrete histories. Exercise
duplicate rows, correlated reads, conflicting observations, rollback,
re-preparation, faults and unsupported or exhausted searches. Compare
with SQLite and the corresponding upstream Tcl cases. Include empty
and populated histories that copy MAIN data to TEMP, rebuild the
original tables, restore from TEMP and drop the backup without
recovery. Check row values and types, counters and visibility at each
boundary. For large unordered groups use the proved delayed assignment
operations only where the query and its consumers justify the represented
orders. A point read restricts later reads to the same assignments.
Unproved symbolic cases require concrete execution or explicit gaps.

## Evidence map

| Contract | Check |
| --- | --- |
| Grammar, expression text and translation | `tests/syntax_ctas_test.py` |
| Column names, types, constraints, defaults and collations | Reduced e_createtable-2.1 to 2.4 and table-8 cases in `tests/conformance_ctas_upstream_test.py` |
| Rollback with index edits and the catalog boundary | Reduced trans-7.9, trans-7.11 and table-19.1 in the same suite. The transaction cases use MAIN because the recorder excludes TEMP. |
| Canonical schema SQL | `tests/model/Catalog/CanonicalCreateExamples.lean` |
| Target errors, no-op, source failure, ties, different scan plans | `tests/conformance_ctas_test.py` |
| Cross-handle publication, TEMP visibility, counters, rollback, expired plans and budget exhaustion | `tests/surface/Programs/Tests/MaterializationRuns.lean` |
| Slot numbering, row width, admissibility and permutation correspondence | `Execution/Dispatch/MaterializeLaws.lean` |

The continuing classifier compares all completed successors. For a limited
write source and the reverse-scan pragma, the measured recorder cannot
capture the run. In these cases use a successful complete native trace
and check it under the continuing contract. No failing statement or
unrecorded suffix can cross this boundary.
