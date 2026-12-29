# Standalone relational delivery

DONE. Relational v1.1 implements the standalone contract.

See [task](20261229-relational.task.md). Base is foundations-03-validation
at 80708c18. The owner accepted standalone delivery and deferred model
migration. The public contract belongs under packages/belay-relational/spec.
See the library at packages/belay-relational and the clients at tests/relational.

## Library and proof clients

Added the seven modules, 17 public import roots, the standalone v1.1
contract and 20 external clients. The Nix check `just test-relational`
built the library and clients with warnings treated as errors. It covers
the short rolling windows and the downstream SQLite equations.
Focused checks include the source identities, Lean warning policy,
Lean file categories and CI scope. The audit, differential runner and
fresh timing measurement belong to the acceptance PR.

## Review and integration

Both automatic review attempts on cbda5e92 returned no usable report.
Retained both records. Independent code reviews prompted clearer proof
sketches and index preconditions, a check against fabricated fields for
any ID, joint selection constraints, and explicit tied and empty pages.
The directory import check identified three clients of an internal module.
All now use the public SQLite model entry point. The Nix relationalTests
target passed after these changes. Focused checks include test_concept_dag.

## Integrated acceptance

The Nix audit, differential check and benchmark launcher have separate
inputs. The real Nix targets passed. See the [acceptance
record](../tests/relational/README.md) for counts and retained outputs.
The benchmark and cached checks use the same compiled Lean workloads.
A changed page result failed the Nix differential target on case zero.
Focused checks include test_source_identity, test_lean_categories,
test_recipe_limits and the integration recipe. The PR baseline and
locked verdict remain part of the final repository checks.

## Audit follow-up

Fixed the list of required clients independently of file discovery.
Extended the runtime policy to the compiled traversal and generated
differential fixtures. The Nix audit and differential checks passed
with both additional scans. Focused source identity checks cover the
shared trust driver. The first PR passed its Nix baseline and verdict.

## Independent review of the acceptance tools

Addressed all six findings for 9cd8ef4b. The digest catches accidental
fixture changes only. It is editable in the same PR as the fixture.
Named the import policy and warm median limit and documented the tested
entry points. The Nix relationalAudit, relationalDifferential and
relationalBenchmark targets passed. Focused checks include the recipe
dependencies in test_recipe_limits.

## Review of the expanded trust checks

Addressed all findings for 8a56e388. The review covered the same
digest, documentation and policy items as the first report. It also
identified the sample count as policy. Named it and clarified the
workload and recipe descriptions. The Nix differential and launcher
targets passed. The focused check covers the justfile recipe graph.

## Standalone delivery

The Nix PR baselines and locked verdict passed on both stack levels.
The verdict recorded 5,887 agreements, 2,039 unsupported cases and no
disagreements across 62 corpora. The Nix scheduled checks passed 56
writer checks. The host checks include test-nix. The release-wide
SQL suites are separate from Relational acceptance.

The completed package and external clients cover A1 through A5.
The owner deferred the first production SQLite consumer on 2026-12-29.
No production SQLite imports, policies or claim counts were changed.
