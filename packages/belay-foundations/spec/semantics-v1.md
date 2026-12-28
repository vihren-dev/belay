# Belay Foundations · semantic contract v1.0

**Frozen 2026-12-28.** The [v1.1 amendment](semantics-v1.1.md) of
2026-12-28 takes precedence for S2, S3, S5 and S6. S1, S4 and S7 remain
unchanged. Read both documents for the meaning of execution and
verification. The [implementation specification](implementation.md)
sets the engineering requirements.

## S1. Deterministic execution

An interface I consists of questions Q and an answer type A(q) for each q.
A world w supplies one answer w(q) of type A(q) for every question.
Repeated requests for q in w return the same answer. Restrict a question
to a nonempty domain before forming it, or use an inhabited raw answer
type with validity conditions on reachable requests. An unused branch
cannot exclude an execution by requiring an impossible answer.

A program is a well-founded tree with three constructors. Each execution
follows one finite path. Branching need not be finite. For any w,

```text
run w (ret a)   = value a
run w (gap g)   = gap g
run w (ask q k) = run w (k (w q))
run w (p >>= k) = match run w p with
                  | value a => run w (k a)
                  | gap g   => gap g
```

All admissible results derive from this function. For a fixed input and
validity predicate V, outcome o is admitted exactly when there exists w
with V(w) and run w p = o. A result set alone loses its association with
the world. Retain that association wherever subsequent computation can
observe it. Services expose finite prefixes. V1 makes no claim about
divergence, probability, fairness or liveness.

## S2. Contracts and evidence

For fixed initial inputs a contract supplies an environment projection
env, permitted environments E and valid worlds V. Require all three laws.

- At least one environment is permitted.
- Every valid world projects to a permitted environment.
- Every permitted environment has a valid extension.

The client classifies inputs and internal choices. Distinct questions can
be correlated. Combining constraints requires a common extension for every
environment claimed to remain permitted. Independence requires a proof
that all claimed combinations extend. Fresh identities alone do not prove it.

Evidence restricts valid worlds. Previous observations and known external
inputs determine the prior. Never assume the candidate reply when judging
it. A conflicting reading excludes its explanations. A malformed or
mis-scoped reading is rejected before use. Missing evidence adds no fact.

## S3. Identity, state and time

Reserve a fresh typed identity at the logical introduction of uncertainty.
Forcing, copying and revisiting that reference preserve its identity.
Distinct introductions on the same path receive distinct identities,
including repeated invocations with equal arguments. Intentional sharing
uses an existing reference. Order of search, forcing and future appends
cannot rename earlier reservations. Equivalent renamings must preserve
evidence, admissibility and all observations.

State is client data. An application step starts with state and a supply
of unused identities. Success carries a value and both successors.
A modeled failure carries an error and both actual successors. Bind
continues on success. A handler continues on failure. A gap propagates
through both and has no modeled successor.

An atomic block restores its entry application state on an escaping
failure and retains the advanced supply. A caught error that leads to
success commits the resulting state. Nested blocks obey the same rule.
Receive external input at its logical event. A snapshot captures the
state at introduction. Later evaluation uses that snapshot and the same
world. A live action instead reads state at invocation.

## S4. Uncertain data

A determined value at index X denotes a function X → A. A family of
possibilities denotes X → A → Prop. Combine correlated operands at the
same index before projecting or aggregating. A known deferred value is
constant. A pending one is evaluated at the shared index. A known result
may bypass an unused request. An optimization cannot suppress an effect
or a gap that the specified execution demands.

Membership, multiplicity, occurrence identity and order are distinct
observations. A permutation preserves occurrences. Equal values can occupy
different occurrences. A map gives at most one value per key. A projection
may combine multiplicities. Partial orders and fixed positions constrain
the same underlying arrangement. Derived views, including a known count
after removal, must agree with their mathematical meanings at every index.

Reuse a summary only for observations it determines. To reuse it after
updates, prove preservation under the admitted continuations. A static
dependency bound guarantees equal values under agreement. For a dynamic
read trace, agreement on that trace must reproduce both value and trace.

## S5. Interactive history

The prior H relates admissible worlds to possible starting states, including
the supply and any client continuation. For an event e, a modeled pair
(w,t) survives exactly when some (w,s) in H executes e to a reply and
successor t, and the reply matches the observation. A missing reply allows
every modeled reply the observation policy accepts. The event still runs.

Keep all surviving pairs. Apply new input evidence to the same worlds.
Keep reachable gaps and unfinished paths separately. An empty table of
known matches alone cannot establish inconsistency. Appending to an
interrupted prefix must preserve the same modeled matches and gaps per
world as batch execution. Do not select one witness as the next history.

## S6. Claims

Establish prior consistency before giving a conformance verdict. If all
explanations were already excluded, report an inconsistent prior. If
prior consistency remains unresolved, preserve that uncertainty.

For a consistent prior, quantify over compatible executions. A compatible
environment is the projection of at least one such starting pair.

| Claim | Truth condition |
| --- | --- |
| Possible P | Some modeled result satisfies P. |
| Always P | Every compatible execution returns a modeled result satisfying P. A reachable gap defeats this total claim. |
| Robust possibility P | For every compatible environment there exists a compatible execution in that environment with a modeled result satisfying P. |
| Internal variation | Two executions at the same environment have distinct visible modeled replies. |
| Exactly one visible result | A modeled result exists and all compatible executions return an equal visible result. |

A modeled error can satisfy P. Partial correctness conditional on success
does not establish success. A gap cannot witness a reply or justify
rejecting one. When exclusion depends on a gap, conformance is unresolved.

## S7. Evidence for conclusions

A checked witness suffices for existence. A universal conclusion or
exclusion needs checked coverage or a proof of the same proposition.
Each interruption must account for the original outcomes per valid world
through completed results, residual work or recoverable checkpoints.
Budget exhaustion, blocked enumeration and a model gap have different
meanings. None is a modeled error. Failure to find a proof proves nothing.

A certificate, tactic, direct theorem or search may establish a claim.
The claim retains its quantifiers, observations and assumptions across
methods. Any external candidate must be checked against this semantics.

## Change control

Keep v1.0 available unchanged. A change to admitted worlds, replies,
successors, quantifiers or evidence requirements needs an explicit new
semantic decision, a distinguishing example and a new version. Equivalent
representations, names, tactics, scheduling and performance policies may
evolve under the existing contract with appropriate refinement evidence.
