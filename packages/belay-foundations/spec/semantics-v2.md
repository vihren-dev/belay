# Foundations v2 execution contract

2026-12-31 • Lean 4.36.0 • [Public imports](modules.md)

This extends [v1.1](semantics-v1.1.md). Existing worlds, programs,
application state, histories, evidence and search keep their meanings.
The new semantic decision is that an operation can have several permitted
replies after fixing the public world. A program can use both kinds of
uncertainty. Its operation rules determine which commitments survive.
No SQL concept occurs in the execution interface.

## One program and two interpretations

The application writes a finite segment in `Exec.Program O A`. A concrete
world for O gives one typed answer per question. Read the same slot twice
and the answers agree. Use `run` directly for this case. It follows one
path and builds no translated program. If an operation needs several
lower-level requests, `interpret (impl f)` implements it with another
program. The handler fold also accepts other monads. Its sequencing law
requires a lawful target and a gap that bypasses every continuation.

The contract interpretation is `interpret (rules r)`. Each rule has
type `(q : O.Q) → Spec J (O.A q)`. At a public world of J a specification
is a predicate on ends. The application can have a different signature
from both the implementation and its public environment.

* `Spec.lift` permits exactly the concrete run, including any gap reason.
* `Spec.choose` permits each value satisfying a predicate. A predicate
  with no witnesses permits no end. It does not report a modeling gap.
* Bind keeps the world fixed. For a value it uses one joint intermediate
  witness throughout the continuation. A gap bypasses the continuation.
  Modeled errors are ordinary values.
* `May` needs a witness. `Must` requires nonempty support and a test true
  of every admitted end. A test for success must exclude gaps.

For example, consider the two requests for the same bit in
[Boundaries](../../../tests/foundations/FoundationTests/Boundaries.lean).
A world forces their equality. A rule permitting either bit on every call
allows disagreement. To share the bit, ask once and bind the result or
save it in the handler state. The public question alone cannot express
this difference. A specification need not have an executable selector.

## What a proof entitles a client to conclude

Fix the valid concrete worlds, public projection and allowed public
worlds with `Contract`. The projection need not be injective. For a
program p and specification m, compare the following at each allowed u.

    concrete(u) = { run w p | w valid, environment w = u }
    permitted(u) = { o | m u o }

`Spec.Refines` proves concrete inclusion in permitted. This transfers
universal safety to valid runs. Contract extension gives at least one
permitted end per allowed world. `Spec.Covers` proves the reverse inclusion.
Both together give equality there by `Spec.exact_iff`. A permitted
counterexample needs coverage or a specific valid witness to identify a
concrete failure. Operation-wise soundness lifts to all clients by
`interpret_refines` or `run_allowed`. Per-request coverage alone cannot
guarantee joint coverage when a world must answer repeat reads consistently.

Stateful rules use ordinary `StateT`. Relate the two initial states and
match each answer together with a related successor, or the same gap.
`interpret_simulates` lifts this local obligation to the entire program.
Apply `Simulates.forget` only after all uses of the commitment. For origin
uncertainty keep the initial state paired with its world as in v1.1.
Applying `Spec.replay_refines` to an existing batch proof transfers it to
each represented live end for any budget schedule. This gives no search
procedure for arbitrary predicates or coverage of unseen public worlds.

## Identity and lifetime

Use a normal session for sequential reservations. External input slots
retain their v1.1 logical identities. For dynamic task trees use
`Supply.forSession` once at the beginning of each event. Each address
contains the session root, originating event, child lineage, local
reservation index, kind and domain. Provision distinct session roots for
independent sessions. A faithful embedding must retain distinct addresses.

1. Reserve at creation. Reuse an address to share the world's answer.
   A new reservation advances the local index even if never forced.
2. Fork in logical spawn order, before dispatch. Give the worker its child
   supply and keep the advanced parent. Local reservations and child
   creation commute. A task's reads never move another task's counter.
3. Save the successor across yields, lost replies and modeled errors.
   Store allocation state outside any transaction that rolls back.
   Copying a checkpoint reproduces its subsequent names. Lean admits such
   copies, so the caller owns this discipline. Resume a continuing worker
   with its supply even if a later session event resumes it.
4. Conditional reservations can shift later indices within the same task.
   Conditional spawns can shift later child ordinals of that parent. Use
   stable input slots or allocate a child in advance when this matters.
   Distinct addresses allow different answers. A contract may correlate them.

## Finite cuts and complete runs

A `Move` executes one terminating program per segment. It returns a result
or yields a checkpoint and an optional event. No event means a silent
yield. The driver owns the budget. Zero segments leave a checkpoint.
`checkpoint` proves that splitting a drive preserves its request tree.
`thread_drive` proves that per-segment handler state gives the same tree
as interpreting the entire finite drive and rearranging its state.

A `Res` is a family of compatible finite cuts. Equality compares every
cut. Bind adds no yield. Guarded recursion has a unique solution when
agreement to depth n entails agreement of the bodies to depth n+1.
`loop_eq` identifies that solution for cursors. Use the cursor to execute
and save checkpoints. A Lean continuation has no automatic disk encoding.

`Schedule.interleave` dispatches one active task per segment, retiring
a returned task at a silent boundary. A pair of active tasks asks the
scheduler. Retiring both precedes the final return. The binary scheduler
makes no promise of fairness or invariance under regrouping. Shared state
and preemption points belong to the modeled machine.

A complete local path starts in a checkpoint and follows the transition
relation at every natural-number index. Terminal frames repeat forever.
`Obs.labelled` preserves yield events in successive frames. A path can
remain pending forever. An empty continuation relation can leave a finite
prefix without any path. Model deadlock explicitly when it is observable.
`Admitted` conjoins a separate whole-path condition such as fairness.
`MustReturn` requires a witness and eventual return of a value on every
admitted path. A gap fails this requirement. `Obs.ends_iff` relates cut
outcomes to whole-path outcomes when the condition accepts each local
path reaching the tested end. Finite branching of pending states suffices
for the local unbounded-chain theorem. It does not imply fairness.

## Substitution depends on observations

| Client needs | Sufficient evidence |
| --- | --- |
| Sequential final results and gaps | Terminal inclusion and pointwise continuation inclusion, by `terminal_bind` |
| Yield timing and event order | Timed trace inclusion through `linear_bind` |
| Branches available at suspension | Finite-depth simulation `Strong`, with related continuations |
| Cooperative composition | Simulate both participants and match scheduler decisions at every index |
| Deterministic timed replay | At a fixed source world use `replay_iff` at all depths |
| Exact demand for reads | Preserve the request tree or include a demand log in the observation |
| Safety over complete executions | Inclusion of prefixes of admitted runs, by `safety_iff` |
| Progress | Prove complete admission and progress or establish the needed closure |

A bare drive propagates a gap and can lose the earlier output list. Use
`protect` for syntax gaps or timed traces for gaps supplied by rules.
A submission that chooses a worker before yielding and one that chooses
afterwards can have identical timed traces but different future branches.
Even all finite prefixes can miss a requirement for recurrent progress.
For additional views, `Obs.criterion` and `Obs.greatest` give the obligations
for substitution through a specified family of contexts.

## Executable acceptance

Run `just test-foundations` from the repository root. The independent
clients in [FoundationTests](../../../tests/foundations/FoundationTests)
check joint results and replay (Mixed), task identities and rollback
(Scoped), distinguishing contexts (Boundaries) and productive streams
(Progress). The clean audit checks the import graph, minimal consumers
and trust assumptions. Run `just test-relational` for downstream compatibility.
