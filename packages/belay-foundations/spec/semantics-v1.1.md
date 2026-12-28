# Belay Foundations · semantic amendment v1.1

**Frozen · 2026-12-28.** Read with [frozen v1.0](semantics-v1.md).
The following rules take precedence for S2, S3, S5 and S6. S1, S4 and S7
remain unchanged. This amendment addresses review findings 1–3.
It does not change the execution tree or the definition of run.

## S2 and S5 · a relation with a declared initial domain

Let W be the world type, V its validity predicate, E the environment type,
and S the initial state, including the fresh supply and client continuations.
A client declares the initial relation I(w,s) **before evidence** and which
parts of initial uncertainty are external. Call a pair satisfying I an
*origin*. These are the inputs for one deterministic batch execution.

Supply a classification c(w,s) of the external starting facts, together
with an independently specified predicate D(e,c) of allowed combinations.
The full external context of an origin is (env(w), c(w,s)). Context equality
means equality of external facts relevant to the claim. It need not compare
whole states. C can be Unit. Contracts may express correlations.

Require all of the following.

1. For each w, V(w) if and only if there exists s with I(w,s).
2. Every admitted origin has an allowed context.
3. For each allowed (e,c), some admitted origin has exactly that context.

Consequently D projects to exactly the permitted environments of S2.
These laws do not require a Cartesian product. For an independence claim,
prove every claimed combination separately. The client must justify I and D
against its domain specification. A list of sampled starts does not by itself
specify the intended domain. Represent intentional restrictions as a declared
contract or evidence. Never silently narrow I during initialization.

Unknown external starting data must be included in the context. Model an
internally chosen initial value as variation within a context. When the
source is unspecified, withhold attribution of variation to internal choices
until it is classified. A claim about the full interaction can include
internal choices made during initialization. A claim about an operation
from one fixed state must fix that state in its assumptions.

## S3 · occurrence of external input

Use separate identities for internal reservations and external inputs.
An external identity consists of a session scope, a stable logical event,
an input kind and a stable occurrence within that event. The question
determines a typed answer and its domain. Every world with the same external
context agrees on the answers to the same external questions.

Give the same occurrence the same identity across compatible paths. Never
compute that identity from the internal supply, forcing order or search
order. Number events in the logical interaction, including lost replies.
Within an event use a declared slot or a logical occurrence index whose
meaning is stable across paths. Counting executed calls is insufficient
if an optional earlier call can shift the identity of a shared later input.

Reading an external input does not advance the internal supply. Reuse an
identity for intentional sharing. A distinct external event can have a
different answer. The program may choose which genuinely different inputs
to request. The rule fixes identity when the logical input is the same.
Validate evidence against the declared occurrence, scope, kind and domain.

## S5 · carry origins and gaps across prefixes

For each admitted origin, run from its own state in its own world. For a
fixed observed prefix its semantic result is one of the following.

- A modeled successor matching the prefix.
- A definite mismatch or conflict with established evidence.
- A reachable gap with no modeled successor.

Keep the origin associated with the result. A mismatch stays excluded.
A gap persists through subsequent events. It may be excluded by independent
evidence incompatible with that origin. Never fabricate a state after a
gap or use a prediction beyond it to discard it. Unfinished analysis is
a separate status that retains the relevant proof or search obligations.

The public relation H(w,t) holds exactly when some admitted start s at w
survives with successor t. This projection suffices for queries that depend
only on those pairs. Keep enough information to recover origin contexts and
gaps for other queries. In particular, two different starts can converge
to the same current state without losing their external classifications.
Alternative representations may merge only under a preservation proof.

## S6 · claims over the prior, including earlier gaps

First restrict by established input evidence and the observed prefix.
A modeled survivor establishes prior consistency. If every origin is
definitely excluded, the prior is inconsistent. If only gaps or unresolved
work remain and consistency is unproved, conformance is unresolved.

For a consistent prior, include modeled survivors **and** still-compatible
earlier gaps. Evaluate the next operation on modeled survivors. Carry each
earlier gap through as a gap. Do this before filtering by the reply under
test. Quantify over the full external contexts of these origins.

| Claim | Truth condition |
| --- | --- |
| Possible P | At least one modeled reply satisfies P. |
| Always P | Every included origin yields a modeled reply satisfying P. |
| Robust possibility P | Each represented context has at least one modeled reply satisfying P. |
| Internal variation | Two modeled replies differ within one full external context. |
| Exactly one visible result | A modeled reply exists and every included origin yields that same visible reply. |

A gap defeats totality and uniqueness. It supplies no witness. A gap
does not defeat robust possibility when another origin in its context
already supplies the required witness. A context represented only by gaps
has no modeled witness. Failure of a positive claim does not by itself
justify an exclusion verdict. Excluding a candidate requires checked
disagreement for every relevant origin, with no unresolved dependence
on a gap or outstanding work.

## Distinguishing cases

Checked examples and design alternatives exercise
a gap in an earlier event, two reservation paths sharing a clock, a dropped
environment and multiple starts per world. These supply the change-control
examples required by v1.0. No automatic migration of prior evidence across
versions is assumed.
