# Prepare and execute SQLite statements

Use `BelaySqlite` for checked preparation, reads, writes, schema edits, transaction control and
setting changes. It uses the [SQLite domain](../belay-sqlite-domain/README.md) and
[Foundations v2](https://github.com/vihren-dev/belay/tree/1cf1ad162eed4ef49b0aa795ff3049a580f5e115/packages/belay-foundations).
Use [the text frontend](../belay-sqlite-text/README.md) to translate SQL.
The [reference engine](../belay-sqlite-model/README.md) still runs the
public predictor. The standalone engine never calls it.

## Run an application

Use `Host.program` for a whole `Belay.Sqlite.Sql` program. It uses
`Write.evaluate` for both reads and writes. The example tries to commit
on an idle connection. SQLite returns error 1, so the client opens a
transaction. The history contains both replies and the new session.

```lean
import BelaySqlite

open BelaySqlite BelayFoundations.Exec

def recover : Belay.Sqlite.Sql Bool :=
  .exec .commit [] fun
    | .error 1 => .exec (.begin .plain) [] fun
      | .done 0 => .pure true
      | .done _ | .rows _ | .error _ => .pure false
    | .error _ | .done _ | .rows _ => .pure false

def start : Session :=
  { connection := { database := {}, counters := .newConnection } }

def choices : World Public := fun _ => 0
def client := Host.program .pinned recover start

#eval match replay (world choices choices) client with
  | .value h => match h.completed with
    | some (ok, s) => some (ok, h.replies.length, s.index, s.connection.snapshot.isSome)
    | none => none
  | .gap _ => none
```

The result is `some (true, 2, 2, true)`. A statement without a supported
execution gives `History.stopped` with its attempted request and the session
before it. Inspect the history for the reason. No reply reaches the client
on that branch. Other branches can still return replies.

Use `Host.Permits` for all histories under one public world. The
`Host.exec_iff` law separates a stop from a reply and its continuation.
Use `record` and `validate` on the same program for replay. A checked
log witnesses a single path. It cannot establish uniqueness.

## Execute a request

Start with an empty database. Each control here has a single outcome,
so the schedules can choose the first alternative at every site.

```lean
import BelaySqlite

open BelaySqlite Belay.Sqlite.Model BelayFoundations.Exec

def initialSession : Session :=
  { connection := { database := {}, counters := .newConnection } }

def first : World Public := fun _ => 0

def beginTransaction := step .pinned ⟨.begin .plain, []⟩ initialSession

#eval match replay (world first first) beginTransaction with
  | .value (result, next) => some (result.reply, next.index, next.connection.snapshot.isSome)
  | .gap _ => none
```

This returns a completion with zero changes, index 1 and an open transaction.
Reuse the returned session for the next statement. A second BEGIN returns
error 1 and advances to index 2 with the same snapshot. A ROLLBACK restores
the saved database. The counters and host position survive it.

Use `step` for a fresh call and `resumePrepared` for a saved handle. Both
check the syntax, bindings and live environment. The statement index selects
the time from the supplied clock. A missing required clock or an unknown
counter read stops the branch. To start with unknown counters, omit
`counters`. Set the initial connection flags to the settings of your host.

The built-in rules handle BEGIN, COMMIT, ROLLBACK and resolved assignments
to foreign keys or recursive triggers. Other ready statements give a gap
unless you pass an `Evaluate` extension. This callback sees checked values,
the handle and the live frame. It returns an effect program. Publication
pairs each reply with its own successor, including retained changes from a
failed statement. A modeled preparation error also returns a reply.
Call `prepare` for the complete prediction and diagnostic trace before a
restriction. At the connection boundary a gap has no reply or successor.

## Read rows

Pass `Read.evaluate` to `step` or `resumePrepared`. For example, execute
`SELECT ?1` with the value 2 on a fresh connection.

```lean
import BelaySqlite

open BelaySqlite Belay.Sqlite.Model BelayFoundations.Exec

def selectValue : Request :=
  ⟨.select [.expression (.parameter 1) none "?1"] none [] none [] [] none none,
   [.integer 2]⟩

def fresh : Session := { connection := { database := {}, counters := .newConnection } }

def readValue := step .pinned selectValue fresh Read.evaluate

#eval match replay (world (fun _ => 0) (fun _ => 0)) readValue with
  | .value (r, _) => some r.reply
  | .gap _ => none
```

This returns one row with one integer. Use `admitsWith Read.evaluate`
to reason about other possible replies. For example, when two rows tie
on the sort key, either can survive LIMIT 1. `Read.allowed_page` proves
that every allowed page comes from ordering the ties before taking the
slice, in both directions. Zero replay selects a deterministic sample.
`Read.query_exact` lifts this result to a successful read whose records
pass the certainty checks or come from a settled compound.

The reader uses the resolved sources, joins, grouping, aggregate calls,
HAVING, DISTINCT and sort keys on the current database. For an uncertain
aggregate it decides the call order before evaluating its consumers.
Closed subqueries with a window can supply a chosen page to their parent.
Correlated reads evaluate against the enclosing row. A reader that needs
an unresolved first row can stop, as can an order-dependent SUM overflow.
Use `Traversal` for the separate typed scan and join experiments with
explicit access strategies. These experiments do not extend SQL dispatch.

## Run writes and schema edits

Use `Write.evaluate` for a connection that mixes reads and writes. The
following client creates a table and inserts two values. An application
can also pass a saved statement to `resumePrepared` with the same evaluator.

```lean
import BelaySqlite

open BelaySqlite Belay.Sqlite.Model BelayFoundations.Exec

def runWrite (s : Session) (request : Request) :=
  replay (world (fun _ => 0) (fun _ => 0)) (step .pinned request s Write.evaluate)

def createT : Request :=
  ⟨.createTable (.ofString "t") [⟨.ofString "x", some "INTEGER", []⟩] [], []⟩

def insertT : Request :=
  ⟨.insert (.ofString "t") none [[.numeric "20"], [.numeric "10"]] [] none
    [.expression (.identifier (.ofString "x") .none) none "x"], []⟩

#eval match runWrite { connection := { database := {}, counters := .newConnection } } createT with
  | .value (result, s) =>
    match result.reply, runWrite s insertT with
    | .done 0, .value (r, _) => some r.reply
    | _, _ => none
  | .gap _ => none
```

This schedule returns 10 followed by 20. The reverse order is also
permitted. `Write.returned_state` proves that delivery order cannot
change the stored rows or counters. An INSERT SELECT source order can
change both. An earlier conflict can prevent a later source fault when
the consumer pulls rows. When SQLite collects the source first, a fault
can prevent even the first write.

The supported source listing is bounded. An incomplete listing keeps a
stop as its first choice and can also admit individual rule-free writes.
Triggers and enforced keys require a single supported source production.
Use `admitsWith Write.evaluate` to account for every outcome. Always
continue with the returned session, including after an error. For
example, FAIL can keep earlier rows and a statement rollback can leave
a new last inserted rowid.

## Clean up revoked sessions

Use `Cleanup.evaluate` as the extension for a single rowid table
`sessions(revoked_at INTEGER)`. It recognizes the resolved COUNT and
DELETE with either IS NULL or IS NOT NULL. It reads the live rows on each
call and uses [Relational](https://github.com/vihren-dev/belay/tree/1cf1ad162eed4ef49b0aa795ff3049a580f5e115/packages/belay-relational)
to select occurrences. Two sessions with equal timestamps still count twice.

```lean
import BelaySqlite

open BelaySqlite.Cleanup Belay.Sqlite.Model

def sessions : List Row := [⟨11, [.integer 100]⟩, ⟨2, [.null]⟩, ⟨8, [.integer 100]⟩]

def history := play true (cleanup false) (initial sessions)

example (rows : List Row) :
    play true (cleanup false) (initial rows) = expected true false rows :=
  cleanup_exact true rows _ false
```

The first flag selects revoked sessions. The second selects a dry run.
Here the client begins a transaction, counts two revoked sessions,
deletes them, checks that none remain, commits and reads zero again.
Rowid 2 survives. With `cleanup true` it rolls back and reads two.
An initial count of zero skips the write. Use `retry` to see how
the host continues after three invalid transaction commands.

Every response in `History` carries the next session. The theorems
`cleanup_exact` and `retry_exact` identify the complete history for any
initial rows and any schedule. Use `Good` to state the rowid, cell and
count bounds and `preserve` to carry them through a statement. The
extension assumes this schema and the pinned profile. It does not
execute CREATE TABLE or handle general queries and writes.

## Interpret the same program

* `replay (world visible hidden) program` follows one path. Each decision
  has a finite bound and an address. The same address and bound give the
  same answer on repeated reads of the same kind.
* `allowed program visible` describes all permitted ends. A public read uses
  the visible schedule. Each hidden choice ranges over its own domain.
  Bind a hidden answer once to share it. Give fresh choices distinct
  addresses for independent replay. Keep a commitment across statements
  in the visible schedule or bind it around the whole client.
* `admits` observes a reply and session, or a gap. Use `admitsWith` for a
  supplied extension. A gap can coexist with a supported alternative.

`capture` creates an in-memory receipt indexed by the input, schedules
visible to the caller and implementation. Its `check` method rejects a
missing, reordered, extra, inconsistent or out-of-range answer. The raw
list by itself carries no input identity. There is no serialized receipt
format. `check_capture` proves replay of every authentic receipt.
`replay_allowed` proves inclusion. It does not imply that one sample
exhausts the relation or that a choice policy covers every SQLite plan.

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
