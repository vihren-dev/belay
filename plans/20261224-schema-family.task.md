# Schema families and qualified reads • 2026-12-24

Status: OPEN. This slice covers explicit MAIN and TEMP reads.

A Lean caller can construct an explicit connection environment with
different tables named t at the same local position in MAIN and TEMP.
The public read path must resolve the two names, evaluate the query and
let the kernel check the exact result. Unqualified table lookup prefers
TEMP. A missing qualified table cannot fall through to the other schema.
The initial database of a two-state observation retains its own meaning.

The schema container provides total MAIN and TEMP, ordered attachment
slots with unambiguous names, and lookup and replacement by identity.
A replacement cannot create a missing slot. Prove the selected value
and preservation of every other slot, including equal positions in
different databases. Keep the existing single-file Database and
MAIN-only entry points. Use the existing evaluator and ADR 0036
concepts, with separate executable and law imports.

The model examples exercise lookup, replacement, invalid slots and
SQLite identifier comparison. The public proof exercises distinct
values, shadowing and missing names. Existing model, public API and
conformance tests protect MAIN behavior. Measure proof changes and
reassess the remaining work on resolution, triggers, transactions,
recording and certification. General DDL, writes with TEMP, shared
locking and attachment SQL belong to later slices.
