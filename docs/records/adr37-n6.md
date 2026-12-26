# N6 — Delayed assignments

Technical specification for [ADR 0037](../adr/adr-0037-nondeterministic-execution.md)
D10, D11 and D15. In progress from 2026-12-26. The acceptance workload is a populated SQLite temporary
backup and restore with observable rowids.

## Proof contract

Belay.Core.Symbolic depends on Belay.Core.Nondeterminism. A representation
denotes a set of concrete objects. A frontier denotes the union of its
members. For an exact step, prove equality to the relational image under
the concrete step, including returned results, state, failures and gaps.
Prove the two inclusions separately when they have different hypotheses.
Composition preserves the direction of inclusion. An underapproximation
can witness membership. An overapproximation can exclude a result.
Agreement needs existence. Neither a sample nor exhausted fuel establishes
a negative result.

Restriction intersects the denotation with a predicate. Observation
takes its image. A sample must belong to the denotation. A complete
enumeration additionally covers it. These are propositions about
specialized operations. No general search engine is required.

## Unresolved rowids

The SQLite model owns the assignment algorithm. Start from the producer's
ordered groups of row occurrences. Assign consecutive slots in delivery
order. Within each tie group, a free slot receives exactly one occurrence
and every occurrence is used once. Equal payloads consume distinct
occurrences. Preserve ranks, existing pins and any visible projection.
Skip a symbolic conversion if a materialization boundary cannot justify
this representation, including an unresolved cut through a tie.

Represent each group by free slots, remaining occurrences and pinned
pairs. Prove the initial denotation by permutation. Prove the well-formed
invariant of equal residual cardinalities and distinct slot ownership.
For a point observation, look up an existing pin or pair the free slot
with a matching occurrence and remove both from the residual lists.
Prove both directions by deletion and reinsertion. A partial observation
can match different rows. Keep all compatible choices or mark a gap.
Never select one matching payload to prove uniqueness.

Count is independent of the bijection. A point update first selects the
old value under the same assignment, then transforms the pinned payload.
Deletion and rollback must retain any constraints needed by surviving
images. A copy with known slot correspondence shares the assignment,
including after one name is dropped. A fresh unordered traversal needs
its own choice. For a transaction, distinguish data restored by rollback
from facts learned about the saved image through earlier observations.
Do not forget the latter.

## Validation

Compare symbolic results with complete permutations on small inputs
including duplicate values, ties, updates, rollback and repeated reads.
Test out-of-range slots, contradictory pins and a deliberately incomplete
fallback. Require the corrected result after restriction for every
subsequent read. Exercise counts, restored rows and a second connection
where the file is shared. Check a large unordered copy without enumerating
permutations. Measure sampling, evidence checking and exhaustive search
separately where each is applicable.

Run Karakeep through the backup, restore and drop in a single history.
Use empty and populated data, compare with SQLite 3.51.0, and retain
per-operation evidence including the first discrepancy or coverage gap.
A hand-written substitute for CTAS or a separate simulation cannot close
this gate. Keep recording traversal, budgets and recovery in the harness.

## Observing physical keys

A direct SELECT over one current rowid table can read `rowid`, `oid`
and `_rowid_`. The catalog still refuses declared columns with these names, including
CTAS targets. Lookup checks declared columns first. Otherwise resolve
the key to the INTEGER PRIMARY KEY or to a hidden INTEGER
cell after the declared columns. Use the actual signed key stored with
the row. Scanning after a deletion must preserve holes. Exclude the
hidden cell from stars and the catalog. A column named by a WHERE
expression takes precedence over an alias in the result list.

This admission covers a single base table without joins, common tables,
nested queries, compounds or initial-state references. Other uses retain
their existing resolution rules. A certificate for a query over declared
columns alone cannot certify a read of an extra physical cell.
