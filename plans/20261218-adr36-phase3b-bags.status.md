# ADR 0036 Phase 3b. Bags status

Created 2026-12-18. DONE.

See the [task](20261218-adr36-phase3b-bags.task.md),
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D4 through D6 and [Codec](20261218-adr36-phase3a-codec.status.md).

## Progress

Inspected the imports in Belay.Sqlite.Model.Bags, Bags.Exec and the
Bags directory. The choice samplers depend on window operations, and
window operations use choices. The two sides need distinct owners.

## File boundaries

Consolidated the 64 files under Bags into five executable modules,
nine law modules and Exec. Bag holds quotient operations and sampling.
Ranked owns arrangements and ties. Choice covers DISTINCT and GROUP BY.
Canonical handles equivalence classes. Window computes the permitted
LIMIT and OFFSET results. The law modules import their prerequisites
directly. The query layers and source checks use the new owners.

Focused checks cover bag and certificate imports, the bag axioms,
package roots, examples, concept dependencies and classifier imports.

## Namespace and dependency audit

Consolidated adjacent namespace and variable blocks and removed
duplicate downstream imports. RowOrder and CertaintyLaws use the
executable facade for Bag operations. OutputResultsLaws imports
the facade for samples.

The fingerprint comparison caught a change in the implicit argument
order of Bag.pick_map_perm. Declaring both type variables together
before the comparison function restored the original order.

The compiled dependency check found Ranked.arrange_flatMap_sample
in the executable graph. Only an output law uses that proof. It now
lives in ArrangeLaws, imported directly by OutputResultsLaws.
The executable graph passes the reachability check. Lake shake
suggested dropping Bags.Exec from Query/Eval/BlockCertificate.
That file uses Bags.Ranked.tieGroups directly, so it retains the
explicit facade import under D4.

## Preservation

The [manifest](https://github.com/vihren-dev/belay/blob/3291cbcee0e95bd4c39f6ba1cdfa282d5e5216bf/plans/adr36-phase3b-bags-preservation.json) records Codec
at `d93adc33`. The Nix comparison matched all 15,236 model and
example declarations with no exceptions. The Nix documentation
inventory checked all 7,762 authored entries. The dependency report
loaded all 1,758 selected modules. The largest Bags module has 276
code lines under scc.

## PR review

The complete review against Codec found two issues. The coverage
path for window results now points to Bags/Window.lean. The coverage
case and production logic are unchanged. Bag.sample_ofList now shares
the Bag block with the other collection laws.

## Completion

The Nix preservation check passed again after review. The full run
passed 608 source tests and 55 subtests. The 26 Nix suites reported
1,625 tests with no errors, failures or skips. The frozen verdict
passed across 62 corpora with 5,824 agreements, 2,102 unsupported
cases and no disagreements. The 56 scheduled checks and 103 host
Nix tests passed. No optional mutation audit ran.
