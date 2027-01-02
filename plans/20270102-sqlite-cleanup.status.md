# P4 · A verified session cleanup client · 2027-01-02

[Task](20270102-sqlite-cleanup.task.md). DONE. Based on P3 at 766cd4e9.
The SQLite production specification v1, Acceptance C1–C6 and the original
M4 command and workload definitions set the scope. The permanent engine
owns execution. SqliteMigration owns the reference comparison.

## Scope and dependencies

Change `vyulurzs` adds a standalone client. The public predictor still
uses the reference evaluator. The installed package pins Foundations
and Relational at `1cf1ad16`. Start in execution mode with the pinned
profile, a fresh connection, no clock, no bindings and the sessions
table. A client chooses one NULL polarity. Its control flow can depend
on any previous reply, including a SQL error. General SELECT, writes
against other schemas and DDL execution remain outside this scope.

* C1. [Text](../tests/sqlite/Text.lean) checks the schema literal, row
  seeding and each written statement. [CleanupLaws](../packages/belay-sqlite/BelaySqlite/CleanupLaws.lean)
  checks actual resolution with or without a saved image.
* C2 and C3. [CleanupStatement](../packages/belay-sqlite/BelaySqlite/CleanupStatement.lean)
  supplies a scoped extension to the checked step. CleanupPredicate
  connects relational selection to the resolved comparison. The
  admission theorem identifies the entire successor. CleanupInvariant
  proves preservation of rowid uniqueness, cell and count bounds on
  both images, including through failed controls.
* C4. [Cleanup.clients](../packages/belay-sqlite-migration/SqliteMigration/Cleanup.lean)
  gives two-way agreement for all finite adaptive clients over these
  five requests, for every public world. Cleanup.sample identifies
  the unique observation. The argument works even for arbitrary
  initial row lists. The permanent proof imports no reference code.
* C5 and C6. [CleanupClientLaws](../packages/belay-sqlite/BelaySqlite/CleanupClientLaws.lean)
  proves exact commit, dry run and retry histories. The
  [installed example](../tests/sqlite/Cleanup.lean) sees only the
  permanent packages. It checks the three behaviors and audits nine
  named claims for logical axioms.

## Comparison

The migration test checks 24 runs over four fixtures, both polarities
and three clients. It tests all 176 prefixes, including the initial
states, against the reference sampler. There are 152 commands, including
24 expected SQL errors. Rejecting the other half of the mixed table
requires checking rowids. Both halves have two rows. Four more controls
check a missing error, a lost or corrupted saved image and a counter reset.

The visible projection uses belay-harness workloads `p4/cleanup` at
central evidence revision `d9a9b5333efbc58b5d11f87a18e700d090b41759`.
Each application trace has a separate ordered readback trace. The
digest in the migration test covers all prefixes. SQLite 3.51.0 in
this configuration reports an experimental source ID distinct from
the pinned profile. The native evidence applies to that build. The
reference comparison and proofs cover private fields.

## Reuse and proof cost

The Nix audit of the installed library compared kernel types and
bodies against 2,875 implementation and 3,642 proof declarations
from S0. No new declaration is a whole-term copy. A separate source
comparison with M4 found no complete declaration copied verbatim
after ignoring comments and whitespace. The counts below exclude
generated helpers, data types and aliases.

| Measure | Definitions | Theorems |
|---|---:|---:|
| Permanent additions over P3 | 24 | 21 |
| Prior definitions used directly by executable bodies and prior theorems used directly by proofs | 11 | 5 |
| Temporary comparison additions | 7 | 21 |

Sixteen permanent definitions implement execution. Eight describe
laws, expected results and invariants. There are also two new types
and two aliases. The 11 direct dependencies comprise five from the
domain, two from P3, one from Foundations and three from Relational.
Including the compiler's helper for playWith adds step and replay.
Preparation is reached through step. The five direct proof dependencies
comprise three from the domain and two from Relational. The audit
found only propext, Classical.choice and Quot.sound across 75 new
kernel theorems including generated ones. These counts describe the
library used and the adapter cost. They do not measure time saved.

## Checks

The Nix migration suite passed all four cases. The installed client
and the optional bridge keep the 100,000-heartbeat ceiling for the
consumer and comparison declarations. The expression completeness,
table rebuild and session preservation examples keep their existing
budgets. The PR reports their timings separately from new workloads.

The focused Nix reports passed for packages, migration, model examples,
documentation, the public documentation inventory, theorem dependencies
and unreached model laws. The installed package report has 15 passing
cases. The dependency report has 38.

## Independent review

AGY reviewed the complete P3 to P4 diff at `c4994587`. Change `qrnrzsyx`
addresses all six findings from `20270102T050051Z-c4994587`. Five
clarify theorem or invariant descriptions, including the assumptions
on the initial session and the effects of resolution. The sixth makes
the reply and history comparison exhaustive. Production definitions,
theorem statements and proof terms are unchanged by this follow-up.

The reviewed revision passed the same focused Nix reports and the
reuse audit. The locked verdict and 56 scheduled checks passed. The
stacked PR records broad verification and proof regression results,
including a timeout in DeleteCoverageCases during the initial run.
