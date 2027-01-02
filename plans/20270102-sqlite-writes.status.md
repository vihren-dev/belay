# P6 · SQLite schema and writes · 2027-01-02

[Task](20270102-sqlite-writes.task.md). Base P5 at e82cdb29.
The design record is research_notes/belay-foundations/sqlite-design/Production
(README, Contracts and scopes) in the shared workspace.
`BelaySqliteDomain/Write` owns the shared row, schema and trigger
operations. The reference retains its effect handler, output and
statement dispatch.
The installed path extends BelaySqlite.Execution and BelaySqlite.Read.
Only SqliteMigration can depend on both execution stacks.

DONE. The PR records broad verification and the proof regression gate.

## Domain extraction · rxnqspop

The domain owns the row, schema and trigger operations, query source
faults and ordered prefixes. The two stacks supply their own visible
orders to the shared bounded producer. The reference keeps its effect
handler, output and statement dispatch. Its model import paths now
re-export the shared declarations. Exposing the moved definitions made
two steps in the UPDATE shape proofs redundant. The conclusions and
hypotheses are unchanged.

The coverage reader, conformance input lists and guard locations now
point to the owners of the original declarations. Two stale input paths
failed the first Nix model runs. The corrected Nix model suite passed
94 cases, including stateful generation. The model examples, 38 theorem
dependency checks and unreached model laws passed. The source inventory
was checked with the focused guards. No new mutation behavior was added.

The Nix kernel audit against the S0 inventory at 76142ef0 found 200
extracted ordinary definitions, two aliases, 17 data declarations and
no named proofs. Of the 200, 197 match normalized source. Kernel terms
match for 104 literally and 95 more with relocated references.
CatalogTable.declaredReplace matches source only. The three producer
helpers that now take callbacks get separate counts.

## Standalone schema and writes · zqpxztmw

Use `Write.evaluate` with `BelaySqlite.step` for one connection. Reads
use P5. Schema changes and row operations share the extracted domain.
A query-fed insert chooses one source production for all of its effects.
It can stop at an earlier conflict or reach a later source fault. The
readiness check evaluates the finite candidate runs before publication.
This can be expensive for many source orders. RETURNING can vary the
order of delivery without changing the saved image or counters.

The migration proofs cover the storage run for all local edits and
lift it to the checked entry for prepared, well-bound inputs with known
clock and counters. They transport admission, constraints and parent
schema guarantees under the original conditions. They compare error
publication, source attempts, individual consumers and the complete
source readiness guard. They do not prove equality of arbitrary
RETURNING projections or equivalence of all adaptive programs.

### Reuse

The Nix kernel audit counts direct calls and dependencies through
helpers separately. The 20 new permanent executable definitions use
47 extracted definitions directly and reach 181 of the 200. No named
proof moved. The ten new permanent proofs directly use two earlier
theorems. They reach 16 in total, eight from P5, three from the read
domain and five from Foundations. The temporary bridge adds three
definitions and 20 proofs. These counts measure dependencies. They cannot measure
authoring time. The shared workspace has the audit under
research_notes/belay-foundations/sqlite-design/P6.

### Evidence

The migration fixture compares 49 paths through 40 scripts and 268
receipts, including six stops. Each completed step compares the live
connection, transaction snapshot, counters and receipt. The controls
cover a stopped sample with a known alternative, sorted RETURNING
with another delivery and transfer orders that store the same cells
but report three or two changes.

The central belay-harness collection at `6e3f5e01affd` holds 45
captures under `p6/writes/`. SQLite 3.51.0 has a different source ID
from the pinned profile. In the native projection, 31 scripts match the
default and four require another schedule. Five match up to a model
stop. They involve a unique-key update, exhausted automatic key, ordered
fallible source, random rowid allocation and faulty JSON source. The
native comparison covers replies, primary errors, counters and transaction
status. It makes no claim about arbitrary SQLite plans.

### Proof timings

Five existing workloads ran serially in Nix with the runtime of each
revision and unchanged budgets. JUnit seconds include driver work and
Lean elaboration. The checks exercise the existing public proof interface.

| Workload | P5 first | P6 first | P6 second | P5 second | Mean change |
|---|---:|---:|---:|---:|---:|
| Expression completeness | 16.670 | 16.598 | 16.576 | 16.485 | +0.06% |
| Table rebuild | 28.004 | 28.245 | 27.839 | 28.153 | −0.13% |
| Session preservation | 6.257 | 7.100 | 6.321 | 6.373 | +6.26% |
| Insertion claim | 2.826 | 2.877 | 2.865 | 2.838 | +1.38% |
| Update claim | 5.666 | 5.523 | 5.436 | 5.507 | −1.92% |
| **Total** | **59.423** | **60.343** | **59.037** | **59.356** | **+0.51%** |

The mean total went from 59.39 s to 59.69 s. Two samples per revision
cannot resolve small changes. This comparison measures proof costs only.

Session preservation had the largest difference. A separate Nix
repeat of that case alone took 6.371, 6.336, 6.267 and 6.345 seconds
in P5, P6, P6, P5 order. The 7.100 s result did not recur. The mean
went from 6.358 s to 6.302 s on the repeat (−0.89%).

### Focused checks

Nix passed all 18 installed-package, eight migration, 94 model,
39 model example, 38 theorem dependency and 16 documentation checks.
Public documentation and unreached model laws passed. The two new
migration checks took 1.52 s for write witnesses and 3.50 s for
correspondence. The Lean checks keep the 100,000-heartbeat limit.

## Review · zyosxnvo

Both AGY reviews of the full diff at `d27c70a7` against P5 returned
no usable report (exit 3). The records are `20270102T103436Z-d27c70a7`
and `20270102T103529Z-d27c70a7`. AGY approval is missing.

A separate read-only inspection found no blocker in source readiness,
transfer checks, incomplete listings, RETURNING or the stated limits
of the comparison. Earlier inspection identified three differences.
The default RETURNING now uses the sorted sample. An incomplete listing
retains a stopped sample as well as approved siblings. On a complete
listing the transfer guard applies only to the main run. The regression
cases exercise all three distinctions.

Two package boundary checks caught private imports on the first PR
run. The source reader now imports the public executable domain.
The comparison imports the public model and SQLite packages. No
definition, theorem or boundary rule changed. The timings above
precede this import correction.
The corrected imports passed the focused Nix selection again, including
the installed consumer, migration and theorem dependency checks.
The repeated kernel audit gave the same reuse counts.

## Package input ownership · mtmoztqs

The host input check still classified the installed write example
as a shared harness file. Include it with the other package consumers
so the comparison still checks the exact input set of each suite.
This changes only the host assertion. The Nix PR report passed 385
cases. The locked verdict is identical to P5 across 62 corpora with
5,887 agreements and 2,039 unsupported cases.
