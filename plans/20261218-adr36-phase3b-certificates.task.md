# ADR 0036 Phase 3b. Certificates

Created 2026-12-18. IN PROGRESS.

[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D2, D4 through D6 and Phase 3b apply.

## Observable behavior

Equality classes and windows retain the same certainty decisions.
Bounded search still distinguishes the first passing candidate,
exhaustion of the candidates and reaching the search limit.
The classifier can use the decisions without loading standalone laws
or candidate generators. Finder clients can still propose candidates.

Related declarations share namespace blocks. Every file stays within
350 code lines measured by scc 3.7.0. No forwarding modules remain.

## Evidence

D6.2 fingerprints against Bags verify unchanged statements, definitions,
names, visibility and axioms. The compiled classifier check, import
tests, Lake shake and package tests verify the module boundaries.
Kernel examples and the full suite exercise the certificate checks
and candidate search. The verdict checks the frozen corpora.

## Constraints

The finder file name identifies its role in the source checks. Query
proofs need the search guarantees while queries need only decisions.
