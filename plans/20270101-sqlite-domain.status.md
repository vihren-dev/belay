# P1 · SQLite domain · 2027-01-01

[Task](20270101-sqlite-domain.task.md) · [Concept boundaries](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)

The approved SQLite production specification calls for a standalone domain
and an unchanged reference path. The model at main 74e1d811 matches the
model used in the S0 extraction and the fbad1154 reference inventory.
The implementation covers packages/belay-sqlite-domain, the model and
its build and verification consumers.

## Extraction

The [domain](../packages/belay-sqlite-domain/README.md) contains the original
159 modules, two entry points and two shared helper modules. All declaration
namespaces are unchanged. Existing clients of the model's four public roots
keep those imports. Direct concept imports now use `BelaySqliteDomain`.
The original evaluator remains the only production evaluator.

* After replacing the module prefix, 156 source files match the original.
  Catalog.DatabaseData uses Support.Sort. Catalog.AddColumnReadLaws uses
  Support.Map. Both Catalog and Bags use the same list operations and proofs.
* Values.Core.Comparison proves totality, transitivity and antisymmetry of
  row comparison. Query.RowOrder uses the proofs for `Resolved.rowOrder`
  and keeps `Resolved.rowBagDecEq` at high priority. Neither bag types nor
  search enter the domain.
* Lean adds `_belay` to the structural ordering instances derived by the
  surface's ScanFilter for types in another module tree. The file removes
  these instances by their generated names and uses the value instance
  locally, as before. SQL comparison policy is unchanged.
* The build, conformance tools, API reference, structural import checks
  and proof inventory now follow both packages. The domain builds with
  Lean alone. The reference model still needs Belay Core.

## Comparison

A one-time Nix comparison loaded the pinned model and the separate domain
in two Lean environments. It checked the original 495 source hashes and
compared declaration kinds, universe parameters, types and bodies. It
normalized private module names and macro scopes. The scope is the original
five concepts, using the S0 inventory for explicit declarations.

| Original inventory | Same in the domain | Explanation |
| --- | ---: | --- |
| 1,690 explicit definitions | 1,689 | The reference owns the row order adapter |
| 1,275 explicit theorems | 1,275 | Includes the original validity hypotheses |
| 208 data declarations | 208 | The names and types remain available |

All five shared list definitions and proofs matched directly. Six generated
initializers for the resolver attributes encode their module in a Lean name.
Their printed bodies differ only in that name. The domain's 9,640 kernel
theorems, including generated proofs, use only `propext`, `Quot.sound`
and `Classical.choice`. The Nix import check compiled the domain example
in isolation and checked by reflexivity that row order uses the original
comparison and instance search selects the sample-based bag equality.

The Nix dependency report contains all 705 selected library modules on
this branch. We compared the five concepts and the two retained declarations
with the original by declaration name. All 564 instance registrations and
1,378 recorded attributes match, including 130 resolver rules and two compiler
substitutions. The law audit covers 3,772 theorems across the two packages,
the original 3,769 plus the three comparison laws. Reachability is diagnostic.
The research branch also contains unrelated libraries outside this comparison.

## Checks

The independent Nix builds of `domainPackage`, `modelPackage` and
`conformance` succeeded. The `publicDocumentation` report checked 8,448
authored entries. The development checks include `just dev-build`,
`just test-source`, the 64 resolver probes and the seven application claims.

The focused Nix reports cover `model` (94), `modelExamples` (36),
`nativeImport` (1), `documentation` (16), `packages` (9) and
`theoremDependencies` (38). They passed after updating the compiler
search path in the bag import check. That check now admits exactly two
shared list modules and checks their imports against the prelude.

A one-time Nix replay sent all 64 frozen restriction scripts to the old
and new runtimes. Every refusal ID and diagnostic matched the original.
All 82 `surfaceClaims` checks passed, including the seven branch claims.

## Review

AGY returned no parseable report for `1baddb86` on either run of
`just review`. Both attempts are recorded in `reviews`. Neither is an
approval. A separate read-only review found one wording issue. The
`sortIfNeeded` documentation now states the total preorder premise for
the stability guarantee. We also clarified the two row comparison
docstrings. The changes do not modify any Lean terms.
The rebuilt Nix documentation inventory still covers all 8,448 entries.
The declaration comparison and refusal replay gave byte-identical reports.
The standalone example and the model adapter checks passed again.

## Checker integration · 2027-01-01

The first full run exposed a consumer that uses the defining module
instead of the declaration namespace. The checker treated generated
constructor indices for `Syntax.RaiseKind` and `Value` as client code.
Its check for alternative implementations then refused to compile a
screen. This made the search miss counterexamples, including a NOCASE
comparison. The old surface failed three checks locally. The Linux CI
run also failed two checks on real schemas.

Screen and Proof now recognize the domain as a library root alongside
`Belay`. As before, the checker assumes those module roots belong to
the library. The check on client implementations, proof exclusions and
kernel certification are unchanged. A second read-only review checked
these boundaries. The existing `surfaceChecks` (32) and
`surfaceSchemaChecks` (5) suites passed, including the negative control
for an application with a replacement implementation.

The reruns used the original time limits. All 126 host Nix checks, the
nine package checks and the 153 frozen corpus checks passed. The PR
baseline and scheduled checks passed. The locked verdict report is
byte-identical to the P1 baseline. All 7,926 cases match, with 5,887
agreements, 2,039 unsupported cases and the same 36 recorded tie witnesses.
No scope has switched to a new evaluator.

**DONE** for the P1 extraction and checker integration. The full combined
run and GitHub checks gate review readiness.
