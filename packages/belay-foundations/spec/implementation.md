# Belay Foundations v1 · production implementation specification

**Ready for implementation planning · 2026-12-28.** The [semantic contract
v1.1](semantics-v1.1.md) is frozen. This specification defines the first
shipping implementation. The [module map](modules.md) governs imports.
The design decisions explain the scope. The [acceptance
suite](acceptance.md) defines observable completion criteria.

## Deliverable

Ship one standalone Lake package at `packages/belay-foundations/` in Belay,
named `belayFoundations`, with library and namespace `BelayFoundations`.
Use the repository toolchain, currently Lean 4.36.0, with Init and Std.
Bare `import BelayFoundations` exports Core only. Each public root builds
independently with its allowed dependencies. External client targets own
domain code and test oracles. No research file is a build input.

Ship documented public definitions, observation equations, proof rules,
a finite reference explorer, an interruptible host driver and executable
consumer examples. Keep tactics optional. A user must be able to run,
explore, replay and prove properties of one handler without rewriting it
for each interpreter. Require no database, native SQLite, Mathlib, solver,
external service or generated symbolic language.

## Delivery order

The table lists prerequisites. The module map defines the permitted imports.
Each row requires its consumer checks. F10 repeats them for release.

| ID | Public roots owned | Requires | Acceptance |
| --- | --- | --- | --- |
| F1 | Core, Contract | — | A1, A2a |
| F2 | Math.Indexed, Math.Collection, Math.Order, Math.ListModel, Math.Fold, Math.Summary, Deferred | — | A3 |
| F3 | Choice, App | F1 | A4 |
| F4 | History, Claim | F1, F2 | A2b, A5 |
| F5 | Tracked, Collection, Collection.Request, Laws.Collection | F1, F2, F3 | A6 |
| F6 | Laws.App, Laws.Loop, Laws.Local | F3, F4 | A7a |
| F7 | Search, Search.Proof, Replay | F4 | A8 |
| F8 | Automation | F6 | A7b |
| F9 | Host | F7 | A10 |
| F10 | External consumers and release checks | F5, F6, F7, F8, F9 | A9, A11 |

## F1 · first implementation change

Create the standalone package and an isolated consumer target. Expose
the following Lean shapes and defining equations from S1 and S2.

```text
Interface.Q      : Type
Interface.A      : Q → Type
World I          = (q : I.Q) → I.A q
Program I α      = ret α | ask (q : I.Q) (I.A q → Program I α) | gap Reason
Program.query    : (q : I.Q) → Program I (I.A q)
End α            = value α | gap Reason
run              : World I → Program I α → End α
Contract W E     = environment, allowed, valid, sound, inhabited, extendsEnv
```

Use a printable gap reason. Supply Monad and LawfulMonad, equations for
all constructors, query, pure and bind, and an extensional theorem that
pointwise equal worlds produce equal results. Require no global equality,
enumerability or inhabitation type class on answers. Contract construction
requires the three base contract laws in S2. F4 lifts them to origins.
Provide an inhabited-world theorem and a Unit-environment constructor from an inhabited validity predicate.
Contract evidence records typed answers and their agreement with a world.

F1 is complete when a clean consumer uses a dependent question family,
runs a branching program and proves its behavior by the public laws,
including the gap case. A separate consumer constructs both example
contracts in A2a. Claim classification belongs to F4. The F1 change leaves
the current Belay surface, SQLite semantics and release behavior untouched.

## F2 and F5 · mathematics and uncertainty

Expose extensional specifications, executable finite list models and
refinement laws separately. Support sets, bags, partial maps, sequences,
indexed families, finite Boolean and natural weights, positive relational
operations, strict partial orders, pins, permutations and occurrence IDs.
Include monoid aggregation, nested conservation, local update equations
and sufficient and stable summaries. Do not require a general algebra
hierarchy or decide equality of arbitrary functions.

Provide known and pending deferred values, map, bind and joint evaluation.
Expose membership, filtering, projection, ordered head and tail, count
and aggregation at one index. Require agreement between ordered and bag
views and a count law. Supply constructors that derive default proofs.
The request bridge reads a deferred value from a saved program and proves
its evaluation law. Known results bypass unused requests.

Optional tracking proves static support or dynamic value-and-trace
agreement. Cache hits require the same computation, parameters, applicable
assumptions and comparable dependency answers. Recompute on any doubt.

## F3 and F4 · sessions and judgments

The caller supplies a root. Require distinct roots when combining
independent sessions. The ordinary API scopes the supply once and threads it
through every successor. Hide raw counters and key constructors there.
Offer a separate explicit low-level interface for manual scopes and
intentional sharing. Choice validates scope, occurrence, kind and
domain and returns a typed question and answer for Contract evidence.
External input keys use session, logical event, kind and stable slot.
Receive leaves the internal supply unchanged. Require an explicit compatible session or renaming
proof before reusing a checkpoint in another namespace.

Expose get, set, modify, throw, catch, atomic, reserve, receive, snapshot,
force, lower and observe. Use the following transformer order or prove
equivalent observation behavior.

```text
App I S E A = ExceptT E (StateT S (StateT Nat (Program I))) A
lower       : App I S E A → S → Nat → Program I ((Except E A × S) × Nat)
```

A modeled error retains the current state and next identity. Ordinary
catch observes both successors. On failure, atomic restores the entry
state and keeps the advanced supply. Expose success, failure and gap
equations.

History retains the admitted world and initial state as an origin.
Require exact world coverage and soundness and coverage of the declared
external contexts before evidence. Keep origin associations and earlier
gaps across event extension. Expose restriction, prior consistency and
the five S6 propositions over full contexts. A genuinely missing reply
alone excludes no modeled outcome, including an escaped error. Apply
any independent policy evidence explicitly. Require the caller to choose
observation and reply equality. A verdict carries evidence for that
specific claim or identifies what is still unresolved.

## F6 and F8 · reasoning interfaces

Expose observation injectivity, bind, catch, atomic, read, write and
allocation laws. Supply frame and separation combinators for nested state.
Provide total trace traversal and invariant-restricted simulation, plus
early-exit and nested-loop rules. Keep application invariants explicit.

Retain the seven refinements from the integrated client trial.

1. Make the query observation law simplify at concrete dependent answer
   types without a client-specific bridge lemma.
2. Let a traversal proof name the element, state and supply binders so
   later steps can reference them reliably.
3. Construct routine existential success witnesses and discharge simple
   arithmetic after the client selects cases and supplies local facts.
4. Require the traversal simulation step only at states related to the
   reference model by the client's invariant.
5. Preserve known cardinality through tail removal, including repeated
   removal past empty. A size query after a draw must succeed even if
   forcing the saved order would reach a gap.
6. Supply a demand operation and a law equating its execution with
   evaluating the deferred view at the result of the saved program.
   A known view can skip the program entirely.
7. Provide start, advance, batch and replay with exactness for arbitrary
   finite event lists and budget schedules. Clients supply observation
   policy and a direct oracle without repeating the replay induction.

Scope simplification. Provide verify, checkSteps and explainGoals with loop
labels, obligation roles and manual fallback. Allow explicit local facts.
Automatic import of all local hypotheses remains optional. No public law
may depend on tactic-generated identifiers or experimental tooling.

## F7 and F9 · search, replay and host

The [verification requirements](verification.md) govern F7, F9 and F10.
Index finders by the declared claim. Require coverage for closure,
three-way evidence restriction and distinct blocked and limit outcomes.
Start with a finite finder over admitted origins. Use deterministic
depth-first order among ready nodes.
Maintain satisfiable paths, pending nodes, blocked nodes and completed
results. Prove coverage per origin, witness reachability, completion and
split-budget resumption for a fixed finder. Supply a theorem reducing
a universal claim to completed cases and residual Must obligations.

Replay owns start, advance, batch, incremental extension and exactness
for arbitrary finite event lists and budget schedules. Retain the prior
on malformed input. Apply well-formed contradictory evidence. Reconsider
blocked work under new evidence. Diagnostic projections cannot establish exclusion by themselves.

Charge one shared unit per processed program node. Put separate limits
on answer generation, fan-out, elapsed time and memory. Bound generation
while it runs. Publish a replacement frontier only when complete or when
its residual is explicit. On cancellation return a safe in-memory
checkpoint or restart instructions for the original prefix. The Linux supervisor
isolates worker processes and checks candidate results. A killed worker
cannot publish a verdict. Report the stop reason,
stage, counters and remaining obligation. No durable checkpoint format
or automatic merging is required.

## F10 · release boundary

Run the [acceptance suite](acceptance.md) from clean consumer builds and
retain evidence of the toolchain, revisions, limits and results. Package
documentation must include a minimal handler, manual proof, interrupted
search and replay example. Keep the two application oracles independent.

V1 excludes SQLite migration, harness integration, solver portfolios,
persistent sessions, automatic invariant discovery and distributed
execution. Phase II may consume the library after release acceptance.
