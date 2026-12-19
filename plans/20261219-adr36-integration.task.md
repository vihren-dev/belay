# Integrate the ADR 0036 stack with main

Created 2026-12-19. IN PROGRESS.

The first affected branch (#558) and each later branch through #576 must
contain main at `71b1e18e` and preserve its previous tip in history.
Each PR must still descend from the preceding PR. The integrated branches
must retain the 55-minute Linux limit, tiered CI and manual mutation
audits, the ModelExamples build, R12, the Lean workflow and delegation
rules. The workspace's mandatory stops still apply.

No Lean sources, package inputs or declaration manifests may change in
the integration. The Phase 4 declaration comparison must still pass before
the cleanup branch. Historical links must keep their original meaning.
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
and the simplification record must distinguish pilot predictions from the
measured results. An unreached theorem alone is insufficient evidence to
remove a capability.

Check ancestry and changed paths for each integrated tip. Check recipe
limits, review ranges, CI routing, documentation and test ownership.
Verify Phase 4 against its preserved inventory and run the complete
verification checks on the final tree.
