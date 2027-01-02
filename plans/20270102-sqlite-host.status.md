# P7.1 · Public connection programs · 2027-01-02

DONE. This covers the ordinary application host only.

[Task](20270102-sqlite-host.task.md) · Base f821fb57 (#672).
The design record is research_notes/belay-foundations/sqlite-design/Production
(Contracts, Acceptance and scopes) in the shared workspace. This change
covers X07 and part of S03 and S15 on an ordinary connection. The public
predictor, multi-schema and multi-handle interfaces still use the reference.

## Application host · sxzzllxz

The domain owns Sql, Reply, sequencing and their structural laws.
BelaySqlite.Host compiles the entire application with one evaluator.
Each reply carries its own successor into the client. A gap retains the
request and the session before it. Other branches can continue. HostLaws
characterizes the permitted histories and proves checked replay sound.

SqliteMigration.Host.traces proves a two-way projection for all public
programs using the replacement statement relation. Host.controls gives
the two-way reference theorem for all clients in the transaction-control
scope. Other clients still need statement correspondence in their scopes.

The migration check imports the unchanged ApplicationBranchKinds fixture.
Six comparisons cover the complete reference samples, including the open
transaction and the missing-clock request. The replacement establishes
the seven application claims independently. The only possible chooser
paths are 1 followed by 100 and 2 followed by 200. A duplicate-key error
allows the following read. The undated clock stops before that read.
The snapshot policy distinguishes BEGIN from an empty DELETE even
though their replies agree. The installed client checks bindings,
alternative support and rejection of missing and surplus log entries.

The central belay-harness catalog at de6e4e3c holds six native paths
under p7/x07/. Each script fixes the continuation. Reverse scan order
produces the second chooser path. The native worker replays all six
prefixes and exports five idle images. BEGIN leaves a transaction open.
The missing clock is a model condition. The adaptive control flow and
the two snapshot comparisons are checked in Lean.

### Reuse

The Nix kernel comparison uses the surface at f821fb57. Its four
selected modules and fixture have unchanged source since fbad1154.
All 14 selected data and implementation declarations match, including
the two types, their constructors and the monad instance. Eleven are
available from BelaySqlite alone. The three public translations remain
on the surface.

All 22 selected proof statements match. Of these, 21 have identical
kernel terms. The remaining proof, sendStatements_append, matches
after relocating one generated simplification lemma. The audit checks
the lemma too. The standalone package receives five of the proofs,
including the lawful monad instance. The other 17 stay on the surface.
These are declaration counts in a selected cohort. The new history,
replay and comparison proofs are additional work. See the Nix audit
under research_notes/belay-foundations/sqlite-design/P7/reuse.

### Focused checks

Nix passed tests.theoremDependencies (38), tests.packages (18),
tests.migration (9), tests.documentation (16), unreachedModelLaws and
publicDocumentation. The host law audit found only propext, Quot.sound
and Classical.choice. The application and migration claims use the same
axiom check and heartbeat budget as the other migration fixtures.
The PR records the independent review and broad verification.

### Proof timings

Five existing proof workloads ran serially in Nix under the original
limits with each revision's own runtime. JUnit seconds include the
driver and elaboration.

| Workload | #672 first | P7.1 first | P7.1 second | #672 second | Mean change |
|---|---:|---:|---:|---:|---:|
| Expression completeness | 16.575 | 16.483 | 16.680 | 16.533 | +0.17% |
| README example project | 27.858 | 27.982 | 27.816 | 27.750 | +0.34% |
| Session preservation | 6.324 | 6.297 | 6.436 | 6.463 | −0.42% |
| Insertion claim | 2.742 | 2.737 | 2.737 | 2.713 | +0.35% |
| Update claim | 5.412 | 5.406 | 5.364 | 5.397 | −0.36% |
| **Total** | **58.911** | **58.905** | **59.033** | **58.856** | **+0.15%** |

The mean total went from 58.88 to 58.97 seconds. Two observations
per revision cannot resolve small differences. The measurements cover
proofs on the existing public surface only.

## Independent review · prppsqmx

Claude reviewed the complete change against f821fb57. There were no
blocking findings. Both suggestions are resolved. The migration guide
now explains the host theorems and links to the application fixture.
The low-path docstring identifies the expected replies and result.
The focused Nix checks above passed again, including all nine migration
cases. No proof or executable definition changed during review.
