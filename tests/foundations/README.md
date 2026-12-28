# Foundations v1.1 acceptance record

The revision for this record is the F10 change on top of the F9 host.
The Nix output IDs below identify the tested inputs independently of
rebases and documentation changes. The [suite](../../packages/belay-foundations/spec/acceptance.md)
defines each check. Use Lean 4.36.0 and run `just test-foundations`
from the repository root. The command builds all clients with warnings
as errors and runs an independent clean audit and the portable host checks.
A10 and the timing measurements also require the Linux commands below.

| Check | Result | Evidence in FoundationTests unless indicated |
| --- | --- | --- |
| A1 | Pass | Core proves the dependent branch and checks all three monad laws. |
| A2a | Pass | Contract covers both clocks, conflicting evidence and independent products. |
| A2b | Pass | Claim proves the twelve classification cells and distinguishes exclusion from prior inconsistency. |
| A3 | Pass | Math covers multiplicity, joins, order, updates, summaries and conservation. |
| A4 | Pass | App checks shared decisions, names across rollback, stable slots and context agreement. |
| A5 | Pass | History and Claim check origin classification, gaps, nonvacuity and reset. WarehouseSession checks the lost error successor. |
| A6 | Pass | Collections exercises correlated views, pending gaps and dependency invalidation. |
| A7a | Pass | Laws, AppWarehouse and LawsWarehouse prove traversal, simulation, framing and arbitrary-list conservation. |
| A7b | Pass | Tactics and TacticsWarehouse repeat the claim with scoped automation. |
| A8 | Pass | Search, Evidence and Replay cover all eight interruption points, limits, proof handoff, evidence and relational replay. |
| A9 | Pass | Original retains 30 assertions. WarehouseChecks, WarehouseClock and CardChecks include independent-choice witnesses. |
| A10 | Pass | All eleven [supervisor tests](../../packages/belay-foundations/host/README.md) passed with delegation. |
| A11 | Pass | [Audit](audit/README.md) and [three-run paired measurements](bench/README.md) include controls and trust assumptions. |

On Linux the client output was `3q24dq2hw28y8i4pja16zyrg06xayl9c`
and the audit output was `m1xmfzbz5cs6401zz55hfczmz0r6fi7b`.
The audit inspected 2,254 project declarations and 1,964 compiler
auxiliaries. It rejected a private runtime replacement even though the
associated proof was axiom-free. The package has 25 roots, one private
module and the Core-only umbrella.

The four protocol traces have 10 warehouse prefixes and 14 card prefixes
including empty prefixes. Testing 13 and 17 budgets respectively gives
368 comparisons before completion and another 368 after completion.
Every comparison includes the assignment index and successor. For 20
nonempty prefixes the paired benchmark reproduced 77 visits with reuse
and 151 from scratch. No work remained unresolved.

The portable suite skips seven tests when delegation is unavailable.
The separate delegated run had no skips. A 128 MiB burst reached the
64 MiB cap in each phase. Cleanup finished 4.86 ms and 2.91 ms beyond
the 300 ms deadline for search and checking respectively. The worker
cannot publish late results. Timing observations depend on the machine.
