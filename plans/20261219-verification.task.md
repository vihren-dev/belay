# Verification by change and event

Created 2026-12-19. DONE 2026-12-19.

Ordinary code changes currently request every regular Nix suite.
The Linux SELECT suite was still at 89% when the 45-minute build
limit expired in runs 50129814614 and 50355258360. The owner wants
to shorten routine verification without losing release coverage.

Routine PRs must compile Belay, exercise package and architecture checks,
run fresh source tests and sampled conformance, and keep the independent
locked verdict. Changed test files must retain their suite coverage.
Infrastructure and judge changes need immediate escalation. Expensive
historical and SELECT checks must run nightly. A release must pass the
full checks on the tagged revision on both native platforms. Mutation
audits are explicit requests only.

The CI routing and workflow tests must cover changed paths, tag events,
schedules, manual runs, errors and required check names. The Nix targets
must reuse existing suite derivations. Compare selected and full reports
on identical inputs. The warm targets are five minutes locally and ten
minutes on hosted PRs. Record what was actually measurable.

Keep review records append-only. A single review covers the complete PR
before broad checks. Preserve the judge lock and cache publication boundary.
