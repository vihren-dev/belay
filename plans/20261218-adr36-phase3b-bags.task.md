# ADR 0036 Phase 3b. Bags

Created 2026-12-18. IN PROGRESS.

[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D2, D4 through D6 and Phase 3b apply.

## Observable behavior

The same queries produce the same bags, including repeated rows.
An ordered query permits the same tie permutations and LIMIT and
OFFSET cuts. Grouping and distinct selection preserve their permitted
choices. Existing clients keep the same names, types, proof statements,
computations, visibility and axiom dependencies.

The files under Bags group related operations and proofs. Each file
has at most 350 code lines measured by scc 3.7.0. Related declarations
share namespace and variable blocks. No forwarding modules remain.
The classifier can still use executable definitions without loading
the separate laws.

## Evidence

- The D6.2 comparison against the Codec baseline preserves every
  declaration in the model and example packages.
- The compiled classifier audit checks reachability. Package imports,
  concept boundaries, Lake shake, checked documentation and the Lake
  manifest agree with the new files.
- Bag examples and kernel checks cover duplicates, ranking, grouping,
  distinct choices, unordered results and window boundaries. Full tests
  and the frozen-corpus verdict confirm integration.

## Constraints

The quotient operations require well-definedness proofs. Standalone
laws belong outside the executable closure. Changing declaration order
can affect automatically generated names and instance selection.
Grouping files can also create a cycle between otherwise acyclic
operations. Paths used by the source checks and coverage tools must
identify the new owners.
