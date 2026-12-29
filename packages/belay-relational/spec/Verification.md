# Integrated acceptance suite

The complete stack must provide these commands and targets.
Run `just test-relational` from the repository root for deterministic
checks and `just test-relational-integration` for a fresh cost measurement.

| Target in build-support/default.nix | Required evidence | Mode |
|---|---|---|
| relationalPackage | Library from declared inputs, warnings fatal | Cached |
| relationalTests | A2 and A3 including the public-only client, plus downstream SQLite comparisons | Cached |
| relationalAudit | A1 import edges, signatures, inventory, trust and negative controls | Cached |
| relationalDifferential | A4 fixture digest, ordered observations, SQLite checks and controls | Cached |
| relationalBenchmark | Launcher, pinned compiler, compiled client imports, benchmark input generator | Cached preparation only |

Each cached check runs in a Nix sandbox with fallback disabled. Include all
transitive packages and exact source inputs in each derivation. Keep the
downstream SQL comparison separate from generic public imports. Use the
real model dependency in the external test package. No test package may be a
dependency of the model. The acceptance derivations must fail on missing
inputs or checks.

## A1 · Package, documentation and trust

Build both roots from clean inputs
with `lake build --wfail`. Compile 17 independent importers and all external
clients. Check actual module edges and the thin root's transitive closure.
Run Belay's compiler inventory separately from its existing default entries
using `tools/public_doc_inventory.py`, the built source root, pinned compiler,
doc tools and one explicit `--entry` per public root. Require every root present,
complete true and all authored declarations and fields checked. Enable
`set_option doc.verso true` in each public file. Review documentation coverage and proof quality manually.
State quantifiers, hypotheses, conclusions, vacuity, examples and defaults.
Use checked name references and short proof sketches for reused or long proofs.

Extend the Foundations environment audit
to every library and acceptance module, including private declarations,
generated clients and compiler auxiliaries. Reject holes, project axioms,
native_decide, unsafe or partial code, opaque substitutions, implemented_by,
extern and csimp. Preserve only the audit's narrowly recognized compiler
exceptions. Permit only propext, Quot.sound and Classical.choice transitively.
Require a deliberate csimp substitution to fail for that reason.

## A2 · Composition

Check all seven clients and [B1–B5](Implementation.md), including the
[SQLite equations](SQLite.md). Compose indexed
partition, realized order and whole-loop computation against a fresh scan.
Transfer through Demand under arbitrary world restrictions, including stale
indexes, a shared earlier reading and a bounds computation that can gap.
Check raw and fused results against an independent fold
for all 43,688 inputs and widths from lengths 0–6, values missing, −2, 0, 3
and widths 1–8.

## A3 · Workloads

Expose the following three interfaces in the external Lean clients. Use
production Foundations for `Interface`, `Program`, `Deferred` and execution.

```text
page (xs : List (Option Nat)) (d n : Nat) : List (Option Nat)
ranks (x y u v : List Nat) : Program I ((Bool × Bool) × (Bool × Bool))
windows (p : Nat) (xs : Array (Option Int)) : Array (Option Int × Nat)
```

### Ordered page

Given an ordered feed with missing keys last, skip `d` and keep up to
`n` present entries. For arbitrary `present : List Nat` and an all-missing
tail, prove equality to `((present.map some).drop d).take n`. At zero
limit return immediately. Otherwise drop `d`, take `n`, then filter.
On arbitrary feeds prove absence of missing output, suffix independence
after `d+n` cells and agreement with an instrumented reader. Its visit
count is zero for `n = 0`, otherwise `min(length, d+n)`. At most `n`
predicates run. Reject a full-list filter and test malformed feeds.
The bound excludes sorting and constructing the feed.

### Regional ranking

Rank two departments (`false`, `true`) in each of two regions (`x,y`
and `u,v`) by descending exact sales, empty total zero. Return each
region's first and last department IDs. Use `I` with natural questions
and Boolean answers. On ties, a true answer puts the second department
first. Lower one deferred orientation per tied region. Prove the world
equation and exact ordered trace in every world. Append `[0]` on a first
tie and `[1]` on a second tie. Strict comparisons contribute no questions.

For arbitrary sales lists characterize the exact set of outcomes under
all assignments and under assignments agreeing at 0 and 1, with no worlds
on the result side. Two ties give four pairs of orientations in the first
case and two in the second. Prove opposite winners impossible in the
synchronized two-tie case.

### Rolling payroll

Prove whole-array equality for nullable SUM and COUNT over each current
row and `p` preceding rows of a single ordered partition. Distinguish an
empty contribution set from nonempty zero. The loop performs one incoming
access per row and one eviction exactly when `i > p`. Prove valid distinct
indices. Require a linear number of iterations independent of width. Guard the
reviewed loop and page source paths separately from value equations.
Revalidate any replacement traversal.

## A4 · Differential observations

Pin 100 input cases by SHA-256
`b9018d70b802fe50ee96e36601cf1dce924ff7d79b14ff4725a40b2a29640d42`.
Use an independent list slice on the ordered-page input and Belay's pinned
SQLite in memory for windows and ranking. Require 600 comparisons covering
pages, whole windows and four assignments. Check 100 native rankings for
inclusion in the model. A native execution cannot establish all outcomes.
Preserve question order, multiplicity, JSON null and integers including
±99999. Require the following seven controls.

| Input | Expected observations |
|---|---|
| Page `[null,99999]`, offset 0, limit 1 | `[]` |
| Page `[null,99999,null,2]`, offset 1, limit 2 | `[99999]` |
| Current row only, `[null,99999,-99999,0]` | `[[null,0],[99999,1],[-99999,1],[0,1]]` |
| Present keys 0 through 10007, offset 10000, limit 0 | Visits and calls `[0,0]`, result `[]` |
| Same keys and offset, limit 3 | Visits and calls `[10003,3]`, result `[10000,10001,10002]` |

A4 uses no timing threshold. Cache by fixture, oracle, compiler, client
and SQLite inputs. No PostgreSQL service is required.

## A5 · Cost

Run the interpreter on 65,536 rows, `p = 8191`, missing every seventh
row. Verify size and last frame on each of six seeds. Report every
sample. Exclude one warmup and require median ≤2,000 ms on the remaining
five. Record environment and fresh execution separately from cache hits.

## Build and verification boundaries

`just test-relational` builds relationalTests, relationalAudit and
relationalDifferential. `just test-source`, `just test-pr`,
`just test-nightly` and `just test-release` must each reach these once.
The integration recipe requires `test-relational`, builds the launcher,
then invokes `bin/relational-bench` outside the derivation. The launcher
provides a pinned interpreter, Python and compiled import paths. No
database or A4 fixture is needed at runtime.

Check cold and warm runs. A benchmark-only change must leave A1–A4
cache keys intact. Every benchmark invocation must produce six fresh
samples. An A4 mismatch must fail `test-pr`. A forced A5 failure must
fail the explicit benchmark without changing deterministic CI results.

* Add the two package builds to `dev-build`. In `build-support/sources.nix`
  select the library, tests, audit and fixtures with narrow inputs. In
  `build-support/default.nix` provide the five targets above. Cache A1–A4 separately from A5. Pass the
  SQLite executable from `nix/sqlite.nix` directly to A4. Use no ambient
  database, host PATH, network, or mutable build tree. Register the A1
  inventory in `build-support/public-documentation.nix` or relationalAudit.
* Classify Lean package and direct fixture paths in REPOSITORY_RULES in
  `tests/test_lean_categories.py`. Add the package to CONSUMER_PACKAGES in
  `tests/lean_warning_policy_test.py`. Extend PACKAGES, COMPONENTS and DYNAMIC
  in `tests/source_identity_inputs.py`, checking new and existing Foundations
  inputs, unrelated changes and generated files. Fully type Python helpers,
  keep each below 200 lines, enforce timeouts and clean up temporary trees.
* Require `test-source: test-foundations test-relational` so PR and release
  checks reach A1–A4. Build the three sandboxed checks together. Run A5 fresh
  via `just test-relational-integration` outside the cache before sign-off.
  After all intended production changes, review documentation, proofs and the
  simplification record. Run
  `just review` before the full suite. Require `just test-source`.
  Retain versions, hash, inventories, audit details, timings, diagnostics
  and downstream comparison evidence. Missing checks leave production acceptance open.
