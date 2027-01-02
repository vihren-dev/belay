# P5 · Standalone reads · 2027-01-02

[Task](20270102-sqlite-reads.task.md). DONE on P4 at f5eb196f.
The production SQLite specification, Contracts, Acceptance and the
scope register specify the boundary. Relevant owners include the
domain resolver, BelaySqlite.Execution and Meaning, the reference
Query operators and the optional SqliteMigration comparisons.

## Scope and ownership

* M06–M08 with M09 and M10 dependencies. A single prepared SELECT
  uses the live database, parameter values, known counters and supplied
  time of its session. The standalone library exposes
  [Read.evaluate](../packages/belay-sqlite/BelaySqlite/Read.lean)
  as an extension. No production predictor or public host switches.
* The [shared domain](../packages/belay-sqlite-domain/BelaySqliteDomain/Read.lean)
  owns the existing source, expression, aggregate and compound operators,
  stable ranking and local certainty tests. Both engines consume these
  definitions. Old import locations forward to their sole owner for
  the comparison period. Path-only changes to the source inventory
  follow the declarations. No mutation campaign or judge change.

## Extraction · ttzxqzrk

The focused Nix checks for installed packages, model examples,
migration, documentation, public documentation, theorem dependencies
and unreached model laws passed with this shared domain. Existing query
laws still compile against their original declaration names. The
permanent reader and comparison guarantees are the next review unit.

## Standalone execution

* The permanent engine owns decisions. A result occurrence keeps
  multiplicity through sorting. A tie can straddle either page boundary.
  The listed sample takes the least retained rows. A predicate-backed
  sample retains the input slice first, then orders that slice. Both
  choices of seed permit every permutation of the original tie.
* An obligation that survives an inner window sees the bound result
  of that closed occurrence. Correlated callbacks retain enclosing
  cells. A SUM whose outcome depends on traversal carries an uncertain
  ending to its compound reader. A skipped UNION ALL operand cannot
  force an overflow on an already complete page.

## Proof scope

The installed consumer imports only permanent packages. The temporary
[step comparison](../packages/belay-sqlite-migration/SqliteMigration/ReadStep.lean)
starts with a prepared single block without children. It requires valid
bindings, required clock and counters, an existing source, a clean
readiness check, a bound window and listability. In every public world
the checked step gives exactly the reference descriptor's permitted
row replies, with the prepared handle, an advanced index and the same
connection. The [classification comparison](../packages/belay-sqlite-migration/SqliteMigration/ReadCheck.lean)
proves both directions for refusal, success, mismatch, overflow and
function failure on the same block inputs.

Keep open the full nested dispatch and demand proof, general correlated
and repeated invocation policies, permission predicates, and an adaptive
client proof for mixed reads and writes. The delivery theorem for clients
requires agreement on each continuing read. P6 owns query-fed writes and
P7 owns routing. Preserve the reference and the older proof inventory.

## Independent evidence

The installed [traversal checks](../tests/sqlite/Traversal.lean) cover
two typed algorithms separately from the SQL admission policy. S8 admits
both the empty result and overflow. S22 checks a shared representative
and the conditions for eliminating the traversal from a projection.
The 250 central harness controls comprise 72 S17, 72 S20, ten S21 and
96 S22 cases. The native projection includes errors and ordered cells.
A typed bare-column witness does not authorize an extension to SQL.

The [comparison driver](../tests/sqlite/Reads.lean) uses real SQL and
a fresh seeded connection for each request. Receipt validation checks
every attempted replay. The comparison observes support, reply phase,
code, labels, ordered typed cells, connection and next statement index.
The gap comparison ignores diagnostic text. The experimental SQLite
3.51.0 source ID differs from the pinned profile. These results establish
behavior on shared cases only. The native run cannot establish coverage
of all plans or the contents of private fields.

## Reuse and proof workload

The Nix audit compares P4 with the S0 inventory at `76142ef0` and
the installed P5 library. For 208 extracted ordinary definitions, 204
have unchanged source after removing comments and layout. The other
four change visibility or exposure. All nine extracted proofs match in
source. Of the kernel terms, 123 definitions and five proofs match
exactly. A further 83 definitions and three proofs match after adjusting
names and internal references. Two definitions and one proof still have
different terms. No reuse credit for those under this stricter test.

| Owner | New executable definitions | New law definitions | New named proofs |
|---|---:|---:|---:|
| Common reads | 23 | 2 | 28 |
| Typed S8 and S22 | 22 | 0 | 12 |

These 45 executable bodies reference 25 of the extracted definitions
directly and 187 transitively including direct uses. The 40 proofs cite
one extracted proof directly, three including indirect uses. They also
use three Foundations and two Relational laws directly. The temporary
comparison costs five definitions, one type and 29 named proofs. Counts
exclude compiler-generated helpers, types and aliases unless specified.
Reachability measures reuse of machinery. It gives no estimate of time
saved or share of proof obligations discharged.

The existing expression completeness, table rebuild and session
preservation workloads keep their original budgets. The installed
consumer and comparison clients retain the 100,000-heartbeat ceiling.
Report timing separately for the existing proofs and new obligations.

## Comparison matrix

The central belay-harness collection at evidence revision
`479788237718` contains 48 captures for 43 names under `p5/reads`.
The original 35 plus five extra alternative cases exposed 35 shared
responses and five stops. Three further regression cases distinguish
canonical delivery of an unordered grouped result, a reached ambiguous
SUM and a UNION ALL suffix skipped by LIMIT. Include those cases to
get 37 shared responses and six stops. The stored projection of the 37
has SHA-256 `f60e54c759fe74121454bf4c28834d7e07a8861bcdadc162582a220b11fba569`.
A statement examines one default receipt and, when supported, three
additional schedules. Three predicate-backed cases have joint fixture
checks. For other ambiguous cases check membership and a witness for
each listed ranking. This finite set leaves untested worlds open.

## Focused checks · wlwrospm

The installed Nix package suite passed 17 checks. The Nix migration
suite passed six checks with 154 replayed receipts, including the 37
native results on shared inputs. Eight ambiguous cases yielded 19
distinct responses. Four of the native responses required a replay
other than the default. All 250 controls across S17, S20, S21 and S22
matched the stored projection, with 196 successes and 54 overflows.
The 96 S22 cases contributed 60 successes and 36 overflows.
Model examples, documentation, public documentation, theorem
dependencies and unreached model laws passed.
The PR records broad verification and the complete proof gate.

## Review · zkmxvptv

A separate inspection found two differences outside the first 40
cases. Sorting the retained slice fixes the grouped sample without
losing alternatives. The operand check propagates uncertain overflow
and prevents an unrealized row from displacing a valid reply after a cut.
The three extra controls cover both changes, including the skipped suffix.

The two AGY reviews of the full diff at `27aacc3b` against P4
returned no usable report. Both attempts exited 3. Keep the two
records, `20270102T073931Z-27aacc3b` and `20270102T074032Z-27aacc3b`.
This is a missing independent review. There is no AGY approval.

### Proof timings

Three existing workloads ran serially on this VM, in P4, P5, P5, P4 order with the matching Nix runtimes and original budgets. Times in seconds come from individual JUnit cases.

| Workload | P4 first | P5 first | P5 second | P4 second | Mean change |
|---|---:|---:|---:|---:|---:|
| Expression completeness | 16.745 | 16.733 | 16.415 | 16.268 | +0.41% |
| Table rebuild | 28.125 | 27.824 | 27.732 | 27.598 | −0.30% |
| Session preservation | 6.257 | 6.262 | 6.262 | 6.252 | +0.12% |
| **Total** | **51.127** | **50.819** | **50.409** | **50.118** | **−0.02%** |

The mean totals were **50.62 s on P4 and 50.61 s on P5**. Two samples per revision give no indication of a material regression on these checks. They say little about small differences. The measurement covers proof checking only.

## Full verification · wsxlwsoz

The first full run caught two import checks still tied to the previous
location of the ranking functions. The compiler checks now include
exactly Support.Rank among the list helpers checked for prelude-only
imports. Only Certificates.Exec can import that helper directly within
Certificates. The finder restriction remains in force. This test-only
change leaves production logic and the proof inputs unchanged.

The Nix model suite passed all 94 cases after the fix. The PR selection
passed 484 checks, the full report passed 1,709 across 28 suites and
the proof regression selection passed 122, all without skips. These
selections overlap. The scheduled report passed 56. The locked verdict
is byte-identical to P4 for 5,887 agreements and 2,039 unsupported cases.
