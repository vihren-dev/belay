# SQLite domain

Use this Lean library to work with SQLite values, syntax, catalogs and
name resolution. It depends only on the Lean distribution.

```lean
import BelaySqliteDomain

open Belay.Sqlite.Model

example (a b : Int) :
    Value.compare (.integer a) (.integer b) = Ord.compare a b :=
  Value.compare_integer a b
```

Choose the import for the work you need.

| Import | Use |
| --- | --- |
| `BelaySqliteDomain.Exec` | Compute with values and catalogs or resolve statements without loading standalone proofs |
| `BelaySqliteDomain` | Also use the specifications and laws of those operations |

The declarations keep their names in `Belay.Sqlite.Model`. For example,
`resolveStatementTraced` takes the resolution context, current schema state
and written statement. It returns the resolution result and the name trace,
including the names that led to a refusal.

Use the [SQLite model](../belay-sqlite-model/README.md) to run statements.
The domain can resolve a DELETE without executing it or choosing a row order.
