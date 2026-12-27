# Typed requests and their interpreters

Technical specification for review, 2026-12-27. Parts 1–3 of the
[ADR 0037 migration](adr37-migration.md). This document specifies S2.
The Lean fragments give proposed interfaces. They describe contracts
and omit imports, namespaces and proof arguments.

## 1. Representation

Extend `Belay.Core.Effects` in the existing package. A request asks for
a value of a specified type. Its kind describes the question, its identity
distinguishes a dynamic occurrence, and the engine defines its meaning.

```lean
structure RequestId where
  path : List Nat
  deriving DecidableEq, BEq, Hashable, Repr

inductive Origin where
  | environment
  | engine

structure Request (Kind : Type → Type 1) (α : Type) where
  id : RequestId
  kind : Kind α

structure RequestSemantics (Kind : Type → Type 1) where
  origin : {α : Type} → Kind α → Origin
  permits : {α : Type} → Kind α → α → Prop
  inhabited : ∀ {α : Type} (k : Kind α), ∃ x, permits k x
```

Derive origin and domain from the kind. A caller cannot turn a clock
into an engine choice. Construct a kind after the data and earlier
answers that determine its domain are available. An empty set of legal
choices must be handled by the producer before requesting an answer.
Nonemptiness is a proposition. It supplies no executable environmental
reading. Retain `Choice X` for operations with a cheap certified sample.

The initial SQLite vocabulary is equivalent to the following family.
A positivity argument rules out selection from zero alternatives.

```lean
inductive SqliteRequest : Type → Type 1 where
  | clock : SqliteRequest Int
  | randomBytes (n : Nat) : SqliteRequest ByteArray
  | permutation (n : Nat) : SqliteRequest (List Nat)
  | select (n : Nat) (positive : 0 < n) : SqliteRequest (Fin n)
```

| Kind | Origin | Domain and owner |
| --- | --- | --- |
| clock | Environment | SQLite VFS time in signed 64-bit Julian milliseconds, including values outside SQL's date range |
| randomBytes n | Environment | Exactly n bytes according to the supplied source and its consumption rules |
| permutation n | Engine | A permutation of `List.range n`, including the empty ordering for zero rows |
| select n | Engine | One index of the producer's nonempty list of permitted alternatives |

Indices designate occurrences, including duplicates. Keep row payloads
with the producer. Query determines legal orders for the version and
statement. Compose independent permitted permutations within ties in
rank order. Use finite selection for a list of scan alternatives. Apply
LIMIT and OFFSET at the correct production boundary. Support certified
partial delivery without forcing a complete permutation. Never infer
free permutation from the mere absence of ORDER BY.

Sampling, membership checks, enumeration, symbolic restriction and replay
codecs are independent capabilities. Prove that a successful sample is
permitted. A missing executable checker cannot validate a proposed value.
Where no justified alternative applies, report a gap.

## 2. Identity and lifetime

Allocate a deterministic path from the invocation root, nested execution
scopes, static site and local dynamic occurrence. Use disjoint tags or
unambiguous segment lengths for different child kinds. A site identifies
an evaluation in resolved syntax or its plan. Distinguish two calls in
`SELECT random(), random()`, rows, nested queries and trigger invocations.
Do not derive identity from addresses, SQL hashes or a global answer index.

- Offer automatic sequential roots and caller-supplied logical roots.
  Require distinct roots for independent invocations. Each execution of
  a reused prepared statement has its own root. Reject conflicting reuse.
- Allocate occurrences only on demand. A branch inherits its parent's
  allocation context. Alternative executions may share a logical path
  without sharing concrete answers. Scheduling, budgets and other
  branches cannot renumber an execution.
- Provide fresh requests and scoped reuse. Reusing an identity requires
  a compatible kind, domain and answer. Keep allocation outside rollback
  state. Re-executing a rolled-back copy makes a fresh choice.
- Scope SQLite time to a native step under [ADR 0012](../adr/adr-0012-query-semantics.md#the-clock-slice-6e).
  Calls for the same reading within that step agree. An expression
  computed once can be reused across steps. A streamed expression
  evaluated again can see a new time. An empty projection or skipped
  branch requires no reading for that expression. Do not equate VFS
  entropy bytes with particular SQL random draws without evidence.
- A stored cell shares the consequences of a choice. Reading it again
  makes no new request for its original value. Retain counters while
  their scope can issue more requests, shared answers through reuse and
  constraints while relevant to observations or proof obligations.
  Retire bookkeeping only when identities cannot collide with retained
  references. Full replay logs are optional.

For exact replay validate the root and site correspondence, dynamic
scope, kind, answer type, current domain and occurrence correspondence.
For example, length alone cannot establish that index 2 still names
the intended occurrence. A root can survive removal or reordering of
an unrelated invocation. An edited site without known correspondence
invalidates its evidence. Check missing, unexpected and inconsistent
answers. Return a replay failure distinct from SQL errors or a forbidden
observation. Guided exploration can retry compatible answers as suggestions
and search for replacements. Validate the new run independently.

## 3. Interpretation

Use `Program.call`, `Union`, `Handler`, `Program.fold` and
`Simulation.fold`. For example, combine `Request SqliteRequest` with
`Basic State Failure Gap` at the consumer. Helpers allocate identities.
Reuse exits, scopes and outcomes. Keep search limits out of SQL outcomes.

| Interpreter | Required behavior |
| --- | --- |
| Concrete | Obtain external facts from the environment. Default to an inexpensive deterministic engine sample where valid. Accept alternate policies with proofs or checked answers. A demanded missing input is a gap. |
| Relational | For fixed environmental answers interpret engine requests by their predicates in `ND`. Quantify over environments in claims. No listing is required. |
| Symbolic | Preserve the relation of answers to their consequences. Interpret selected operations compactly. Resolve concrete values before ordinary continuations inspect them. |
| Replay | Supply validated typed answers under the requested replay mode. Reuse the concrete machinery. Native observations need not form a complete replay log. |

Bounded enumeration realizes the relation executably. Use the incremental
fold in [component operations](adr37-components.md). A completed listing
must cover every permitted value. Every returned value must be permitted
even on an early stop. Partial sampling need not decide uniqueness.

For a backup of names and timestamps, the reference materialization asks
for a permitted delivery order and time when evaluated. The symbolic
handler can store a residual permutation instead of listing orders. Expose
that operation explicitly to the interpreter. A continuation expecting a
Lean list cannot consume a symbolic permutation directly. Prove the lifted
operation equal in denotation to ordinary execution including failures,
demand, request sharing and successor state. Use the verified frame fallback
where no such procedure applies. Preserve the deterministic path.

### Proof and test obligations

Prove freshness, shared consistency, deterministic allocation on a given
path, branch isolation, rollback safety and erasure of bookkeeping relative
to the intended sharing semantics. Prove concrete soundness, enumeration
soundness and conditional coverage, replay validity and reproduction for
complete evidence, and symbolic soundness and coverage in their stated
directions. Exactness requires both. Lift primitive proofs through calls,
continuations, scopes and abnormal exits. Use the relation as reference.

Compare complete traces and associated successors on small programs.
Include stored copies versus fresh evaluations, rollback and recopy,
data-dependent requests, order-dependent errors, duplicate occurrences,
a tie crossing LIMIT, reordered roots, changed domains and malformed
replay evidence. Check the same computation with all four interpreters.
Use native tests for cached and row-dependent clocks across multiple steps,
repeated calls within one step, empty input, missing inputs and time
in defaults. Distinguish a known fixed time from missing evidence.
