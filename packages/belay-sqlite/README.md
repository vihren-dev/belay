# Prepare SQLite statements

Use `BelaySqlite` to resolve a written statement, inspect the decisions
that resolution made, and reuse the result with new values. The package
requires only the [SQLite domain](../belay-sqlite-domain/README.md).
Use [the text frontend](../belay-sqlite-text/README.md) to translate SQL.
Use [the existing model](../belay-sqlite-model/README.md) to run SQL.

## Check a request

This example prepares the syntax for `SELECT ?1`. Its callback returns
the checked values. It does not execute the query.

```lean
import BelaySqlite

open BelaySqlite Belay.Sqlite.Model

def request : Request :=
  { written := .select [.expression (.parameter 1) none "?1"] none [] none [] [] none none
    values := [.integer 2] }

def checked : Except Stop (List Value) :=
  request.check .pinned (.initial .pinned []) (fun _ values => values)

example (p : Prepared) (ctx : ResolveContext) (state : ResolveState) :
    p.refresh ctx state = prepare ctx state p.written := p.refresh_eq ctx state
```

Use `BelaySqlite.Exec` for computation alone. Import `BelaySqlite` to
include the proofs. For example, `prepare_erase` gives the original
resolution result and name trace, including failures.

## Reuse a handle

Call `prepare` with the context, resolution state and written statement.
Use execution mode for a statement to run and description mode to inspect
a schema. The result has three cases.

* `ready p` gives you a handle. Keep the original syntax in `p.written`.
  The resolver's prediction in `p.predicted` does not change the connection.
* `failed` reports a SQLite prepare error.
* `restricted` identifies an operation outside the modeled subset.

To reuse a handle, construct the new request from its written syntax.
The hint carries a proof that the syntax matches.

```lean
def rebind (p : Prepared) (profile : Profile) (state : ResolveState)
    (values : List Value) : Except Stop (List Value) :=
  let next : Request := ⟨p.written, values⟩
  next.check profile state (fun _ vs => vs) (some ⟨p, rfl⟩)
```

`Request.check` compares the profile, mode, catalog, saved catalog and
settings. A mismatch causes fresh preparation before any binding check.
On success it checks the supplied values and passes them to the callback.
Use the callback to check runtime support against the live session on
every call. It can return any result, including a failure or a set of
observations. The guarantee in `Request.check_eq_fresh` applies to the
same callback on both paths.

Parameter numbers start at one. With `?3`, supply two NULLs before the
third value. Missing trailing values read as NULL. The checked interface
rejects extra values, slot zero and values outside the profile's bounds.
The existing raw evaluator still ignores extra values.

## Inspect resolution

Use the name trace for diagnostics at the original use sites. Use
`p.log.toList` for visits in the expanded scopes. Each operand retains
the written expression, resolved value and affinity. Insertions retain
the target positions. Ordinary query blocks retain grouping, aggregate
slots including hidden calls, and the decision about the representative.
Visit order distinguishes repeated operations even at the same path.

The log covers these resolver operations. It does not count executions.
The outer compound query and synthetic system-table rows have no ordinary
block visit. Some schema and trigger checks do not record name occurrences.
The complete written and resolved statements remain available on the handle.
