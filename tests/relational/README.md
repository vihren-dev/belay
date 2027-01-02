# Belay Relational acceptance tests

Run `just test-relational` from the repository root to check the Lean
clients, the public API and runtime audit, and the differential cases
against pinned SQLite. Run `just test-relational-integration` to repeat
the timing measurement after those checks. Each invocation measures
six fresh samples. The first sample warms up the interpreter.

The [test root](RelationalTests.lean) imports all external Lean clients.
Start with [Public](RelationalTests/Public.lean) for an example that uses
only definitions. The seven modules whose names end in `Client` check
the individual contracts. Other clients combine these operations.

- [Dynamic](RelationalTests/Dynamic.lean) resolves groups and ties after
  the input becomes known. [DynamicChecks](RelationalTests/DynamicChecks.lean)
  compares bounded peer choices with all permutations and shows how a
  position code can select a different row after a deletion.
- [Solution](RelationalTests/Solution.lean) defines the page, regional
  ranking and rolling sum workloads. [Demand](RelationalTests/Demand.lean)
  checks request order, page visits and array index bounds.
- [Edges](RelationalTests/Edges.lean) checks a nullable exclusion predicate
  and signed overflow. [Short](RelationalTests/Short.lean) compares both
  rolling readers with a fresh fold for 43,688 input and width pairs.
- [SqliteBridge](RelationalTests/SqliteBridge.lean),
  [SqliteDistinct](RelationalTests/SqliteDistinct.lean) and
  [SqliteSort](RelationalTests/SqliteSort.lean) compare the library with
  the SQLite model. Only these test modules import the model directly.
  Neither production package depends on the other.

## Acceptance record

The Nix checks use Lean 4.36.0 and SQLite 3.51.0. The independent
package and clients build with warnings treated as errors.

| Nix target | What the check observed |
|---|---|
| relationalTests | 20 external clients and their root, including the three public SQLite model clients and 43,688 short windows |
| relationalAudit | 17 public roots, 21 extension signatures and defining modules, 249 of 249 authored items documented |
| relationalDifferential | 100 inputs, 600 ordered comparisons, 100 native rankings admitted and seven controls |

The audit inspected 1,625 project declarations and 1,294 compiler
auxiliaries. It rejected a private compiler substitution. The traversal
check compared five compiled bodies and distinguished an eager filter
from the bounded page. A changed page in a temporary copy failed the
differential check on the first observation. The required page was
`[2,2,4,6]` and the faulty reader returned `[]`.

The fixture digest and required observations are in the
[verification contract](../../packages/belay-relational/spec/Verification.md).
The audit output contains `audit.txt` and `coverage.json`. The differential
output contains `comparison.txt`. To inspect them, use the paths printed
by `just test-relational`. The timing command prints fresh measurements
and checks every final frame. Its warm median limit is 2,000 ms.

The audit fails if any of the 20 required client imports is missing.
The audit also checks the compiled traversal fixture. The differential
target compiles the generated workload and checks its declarations
before accepting its output. Both use the Foundations runtime policy.

## A5 timing record

The reviewed launcher at `521f79bb` ran the compiled workload with the
Lean 4.36.0 interpreter on Linux x86_64. The Intel Xeon E3-1275 v6 had
eight logical CPUs at 3.80 GHz. Other builds were active. The workload
used 65,536 rows and a frame with 8,191 preceding rows. It checked the
final size, sum and count for every seed. The first sample warmed up
the interpreter. The table gives elapsed milliseconds.

| Preparation | Warmup | Seed 1 | Seed 2 | Seed 3 | Seed 4 | Seed 5 | Warm median |
|---|---:|---:|---:|---:|---:|---:|---:|
| Rebuilt A4 and launcher | 76.85 | 76.29 | 78.35 | 78.39 | 80.35 | 78.49 | 78.39 |
| Reused Nix outputs | 143.65 | 103.94 | 110.28 | 122.85 | 97.93 | 105.43 | 105.43 |
