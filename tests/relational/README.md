# Belay Relational acceptance tests

Run `just test-relational` from the repository root to check the Lean
clients and the downstream SQLite equations.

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
