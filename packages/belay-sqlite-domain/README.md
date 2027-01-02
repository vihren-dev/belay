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
| `BelaySqliteDomain.Forms.Syntax` | Construct written statements before name resolution |
| `BelaySqliteDomain.Codec.Syntax` | Read or write statement JSON in the text frontend's format |
| `BelaySqliteDomain.Codec` | Also encode data as Lean terms and preparation diagnostics as JSON |
| `BelaySqliteDomain.Read` | Apply pure source, group, compound and window operations to a resolved query with supplied inputs |
| `BelaySqliteDomain.Write` | Compute row changes, constraint checks, trigger actions and generated values on a supplied image |
| `BelaySqliteDomain.Exec` | Compute with values and catalogs or resolve statements without loading standalone proofs |
| `BelaySqliteDomain` | Also use the specifications and laws of those operations |

The two evaluators share `Belay.Sqlite.Sql`, `Belay.Sqlite.Reply` and
`Belay.Sqlite.sendStatements`. Import `BelaySqliteDomain.Exec` to build
a program. Use `BelaySqliteDomain` for the monad and concatenation laws.

Resolution declarations keep their names in `Belay.Sqlite.Model`. For example,
`resolveStatementTraced` takes the resolution context, current schema state
and written statement. It returns the resolution result and the name trace,
including the names that led to a refusal.

Use the [SQLite model](../belay-sqlite-model/README.md) to run statements.
The domain can resolve a DELETE without executing it or choosing a row order.

Use [standalone SQLite](../belay-sqlite/README.md) to keep a checked
handle and bind values. The handle includes the visits that
`resolveWithEvidence` records before expression and query rewrites
lose the written form.
