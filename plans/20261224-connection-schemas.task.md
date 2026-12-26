# SQLite connection schemas • 2026-12-24

Status: DONE. Extend the [schema read pilot](20261224-schema-family.task.md)
through ordinary SQL, stored definitions, transactions and system execution.
The model covers the existing subset with MAIN and TEMP on one or several
sequentially stepped connections. ATTACH, DETACH, CTAS, WAL, shared cache
and concurrent cursors remain outside this change.

## Observable contract

A SQL script carries its connection through every statement. A new
connection views the supplied file as MAIN and starts with an empty unopened
private TEMP. Preserve main-only runs, assertions, imports and projections.
A one-database result cannot serve as a session continuation.
Two-state initial reads remain independent of current schemas.

Preserve written names, aliases, qualification and TEMP syntax. Dynamic
lookup searches eligible CTEs, TEMP and MAIN. Explicit names bypass that
search. Respect DDL destination rules, fixed persistent definitions,
dynamic TEMP definitions, pragma-specific behavior, columns, joins and
correlated queries. Bind by schema and local position. Handle tables,
views, indexes, triggers, metadata, keys and sequences. Keep name traces,
access requirements and statement error phase accurate.

Writes can read another schema. Publish every completed nested change to
the working family before the next effect. Track alternatives, counters
and images together. Check trigger binding, ordering across hash growth,
ALTER rewrites, reload, peer drops and orphan definitions. A constraint
failure restores the images required by its conflict algorithm, with
SQLite's distinct counter behavior.

Transactions have a shared boundary with per-schema accesses and rollback
images. Track TEMP opening history and schema loads separately. Preparation
can affect them even without execution. Check dependencies when starting
a prepared program and distinguish legacy invalidation from automatic
reprepare. Match busy acquisition and cleanup, retryable explicit commit,
implicit rollback, peer refresh and close. Private images never enter the
file store. Keep the existing clock and nondeterminism semantics.

## Verification

Use pinned SQLite 3.51 on equivalent connections, kernel-checked public
examples, existing model, API, dependency, proof-cost and conformance
suites. Cover same-position objects, cross-schema INSERT SELECT including
failure and row-order alternatives, foreign keys, AUTOINCREMENT, views,
four and five TEMP triggers, nested errors, ALTER, cold versus warm
preparation, conflict with an exclusive peer, rollback and visibility.
Include in-domain sequences from temptable-4, index-21.1, view-1.1.101,
view-14.1, autoinc-4.2, fkey2-14.2tmp.2.1, trigger7-1.1 and temptrigger-4/5.
Prove frame and rollback properties, local ownership, MAIN specialization,
private isolation and a public TEMP backup. Check all existing claims,
source boundaries, maintained Lean size and any execution costs.

## Boundaries

Keep one evaluator. A positional scan frame cannot be used for name lookup,
writes or publication. Catalog positions are meaningful only in their
owning slot and version. Retain the single-image algorithms and their
proofs where the operation is local. Follow ADR 0036 and separate law
imports from executable modules.
