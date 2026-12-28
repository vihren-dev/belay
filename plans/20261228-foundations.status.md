# Foundations status • 2026-12-28

DONE. [Task](20261228-foundations.task.md). The approved specification
is Belay Foundations v1.1. The source package is packages/belay-foundations.
Acceptance includes the public consumer suite, import and trust audits,
host controls, package builds and repository checks.

- Started a dedicated workspace from main at 74e1d811. No SQLite capability
  or judge changes are planned.
- Independent review. Clarified the propositions and enumerated the live outcomes. Added event and rollback regression tests. Nix foundationsTests passed all 43 jobs.
- F1. Nix foundationsTests passed A1 and A2a with only Core and Contract.
  The external consumer target participates in source checks and the local build.
- F2. Nix foundationsTests passed A3 on the independent mathematical roots.
- F3. Nix foundationsTests passed A4 on identities, rollback and external slots.
- F4. Nix foundationsTests passed A2b and A5. The [shipping specification](../packages/belay-foundations/spec/implementation.md)
  includes the frozen rules and acceptance criteria. Research-only links
  appear as plain text in this copy.
- Independent review of 76be9f4d returned no usable output on both attempts. Both records are retained.
- Additional review found vacuous exclusion and missing external coherence.
  Exclusion now requires a modeled prior. External request certificates
  prove agreement within each context. Nix foundationsTests passed with
  both regressions and explicit observation equivalences.
- F5. Nix foundationsTests passed A6 including trace invalidation and count reuse.
- Reasoning review. Added explicit constructor cases, statement details, proof sketches and named test groups. The Nix consumer suite passed.
- F6. Nix foundationsTests passed A7a, including conservation without automation.
- F8. Nix foundationsTests passed the A7b automated proof of the same claim.
- F7. Nix foundationsTests passed A8 on interrupted search, evidence and replay.
  Nix foundationsTests also checked rejected candidates and repeated answers against separate generation and fan-out caps.
- F9. Nix foundationsTests built the portable host. The Nix audit
  skips seven hard-limit tests. Delegated Linux runs are local measurements
  only. See packages/belay-foundations/host/README.md for the procedure.
- F10. Nix foundationsTests and foundationsAudit passed A1–A11's
  portable checks with 101 build jobs and 27 audited modules. See the
  [acceptance record](../tests/foundations/README.md) for all gates,
  including the separate delegated environment and measurement commands.
- Final validation. The reviewed Nix foundationsTests and foundationsAudit
  outputs are identified in the acceptance record. They cover 23 consumer
  modules and 27 library modules. Recorded resolutions for all findings.
  The PR baseline and locked verdict passed during integration. The full
  repository suite is separate from the Foundations acceptance checks.
