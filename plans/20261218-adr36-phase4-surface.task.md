# ADR 0036 Phase 4. Belay surface

Created 2026-12-18. IN PROGRESS.

[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D2.2, D5, D6 and Phase 4 govern this change.

## Observable behavior

A client importing Belay keeps the same SQL literal, script, claim,
tactic, checked command and documentation behavior. Proof cost
collection remains opt-in. The command-line checker continues to
load compiled code and report SQL errors at the original locations.

The 344 leaves under packages/belay/Belay/Sqlite belong to six
acyclic concepts after consolidation. Syntax owns static forms
and source records. Program owns execution and editor metadata.
Claims owns propositions and their laws. Tactics provides automation.
Check owns executable checks and counterexamples. ProofCost needs
only Syntax for source records. Each merged file has at most 350
code lines under scc 3.7.0. No old-path forwarding modules remain.

## Constraints and evidence

Keep plain Lean files and the native parser linkage. Preserve names,
registration order where observable, the public roots, the package
lakefile and the distinction between static forms and elaborators.
Update paths in tests and maintained documentation.

The surface suite exercises elaboration, tactics, checking, proof
costs and installed consumers. The concept graph test rejects any
directory cycle. Check compiled dependencies and validate import
removals with focused Lake rebuilds. Apply the same decision 16
normalization to both Nix inventories and compare against the parent.
Tests must distinguish a module move from a changed registration,
handler computation or private quotation target. Run the repository
review and verification gates. No inherited declaration may disappear.
