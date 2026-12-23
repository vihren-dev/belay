# Verified substitutions status

Created 2026-12-23. DONE. [Task](20261223-compiler-rewrites.task.md)

- Base is the Lean 4.36 upgrade, 9a5b16f3. See
  [ADR 0036 D4 and D6](../docs/adr/adr-0036-concept-modules-and-encapsulation.md),
  tools/theorem_dependency_exporter.lean and tools/theorem_dependency_classifier.py.
  The affected model concepts are Values, Bags, Catalog and Query.
- Proposed D4.2 and D6.3 and added the compiled registration check. The Nix
  tests.theoremDependencies report passed 37 tests, including acceptance of a
  substitution with a private dependency and rejection of local and consumer
  registrations. The supporting exporter adds six Lean code lines.
- Addressed review of the amendment. Kept the prior D4 rule visible, described
  the registration filter, named the classifier attribute and covered scoped
  registration. The revised Nix tests.theoremDependencies report passed 38 tests.
- Amendment ready for owner review. The Nix PR reports and frozen Verdict
  passed on 734bdca0. The model substitutions follow in the dependent PR.
- Defined four function equalities. Compare two integers directly, sort a bag
  only when necessary, check adjacent sorted rowids for duplicates and reuse
  sorted scans when rowids are unique. Preserve the reference scan for
  duplicate rowids and WITHOUT ROWID tables. The Nix tests.model report passed
  93 tests, including the axiom audit. The tests.modelExamples report passed
  28 tests. The dependency check on the model also passed.
- Updated the axiom audit description after review. The Nix comparison below
  uses the same package sources as the model checks.

## Combined cost in the public prediction tool

A standalone Nix check compared the conformance runners from 9a5b16f3 and
the provider tree of this change. Both ran on the same host with Lean 4.36.
Every input was supported. Predictions matched byte for byte in all pairs.

The check sent three identical translated inputs per process to
`conformance-runner --predict`. Each input starts with
`CREATE TABLE t(id INTEGER PRIMARY KEY, b INTEGER UNIQUE)` and the rows
`(i,i)` for i from 1 through N. Each script has one statement. The check
alternated which revision ran first, discarded one warm-up pair and took
seven measured pairs. The table shows median child CPU milliseconds per
input including startup, decoding, model evaluation and output. It excludes
SQL translation. The ratio divides the two medians.

| Statement | N | Base | Combined | Ratio |
| --- | ---: | ---: | ---: | ---: |
| `INSERT INTO t VALUES (201,201)` | 200 | 45.95 | 17.76 | 2.59× |
| `SELECT b FROM t` | 200 | 16.40 | 15.27 | 1.07× |
| `SELECT b FROM t WHERE id=76` | 200 | 15.77 | 13.38 | 1.18× |
| `SELECT count(*) FROM t WHERE b > (SELECT avg(b) FROM t)` | 100 | 465.69 | 250.25 | 1.86× |
| `SELECT x.id FROM t x JOIN t y ON x.b=y.b` | 80 | 45.78 | 27.20 | 1.68× |

The INSERT benefits most in this set. Small differences on the shared
host need confirmation. The check measures all four substitutions together.
It does not estimate individual contributions or general throughput.

## Completion

The Nix PR reports passed, including tests.model, tests.modelExamples
and the 38 tests in tests.theoremDependencies. The compiled export lists
the four expected compiler registrations. The frozen Verdict passed.
Its counts and full report match the base report byte for byte.
