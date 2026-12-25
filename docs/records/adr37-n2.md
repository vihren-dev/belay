# N2 — Scoped internal programs

Technical specification for [ADR 0037](../adr/adr-0037-nondeterministic-execution.md)
D5A–F. Proposed 2026-12-25. Implemented 2026-12-26. This milestone validates the language on small
operations. N4 owns the production SQLite translation.

## Contracts

Keep the existing host program in the Nondeterminism concept. Introduce
a separate `Belay.Core.Effects.Program Op Scope A`. The two vocabularies
have types `Type → Type 1` and `Type → Type → Type 1`. The syntax has
return, call and a scoped call with one nested body. Bind composes with the
continuation of each instruction and leaves the scope's body unchanged.
Prove the monad laws by induction on the first program. Scope boundaries
must not capture later work.

Define capability classes for reading and replacing state, compact choices,
nonlocal exits and unsupported behavior. A choice has an independent
predicate and a permitted default witness. This supplies nonemptiness and
a constant-time access path to an already supplied sample. A witness can
be an occurrence or permutation. Avoid a list of all possibilities.
Represent the basic operations with a typed vocabulary and supply instances
that build programs. Use parameterized operations for each engine. Compose
two independent instruction families via typed injections at the parent
concept. Domain-specific capabilities can use those injections without
depending on the other vocabulary.

Use a generic fold into a monad with one ordinary operation handler and
one scope handler. A scope sees the interpretation of the body before
the enclosing continuation. Prove that the fold preserves bind assuming
the target monad laws. Prove a relational theorem for two folds. Assume
related returns and calls, closure under sequencing related computations
with pointwise related continuations, and related scope handlers on related
bodies. The call case uses the induction hypothesis on each reply. The
scope case uses it both on the body and on the continuation.

## Semantics and sample

Interpret the basic operations over concrete state. A successful result
or a nonlocal exit carries the exact successor. Unsupported and divergence
propagate. Reuse the N1 outcome vocabulary with an error-preserving result
type for exits. Internal control flow remains separate from the application
reply. Define the mathematical interpreter as a set of possible outcomes
at each initial state. Give the executable interpreter a single outcome.
A read returns the current state, a replacement returns unit and the
replacement state, and a choice leaves state unchanged. A raised exit
retains the current state until an enclosing handler acts on it.

Prove sample membership for the basic operations and their compositions
at every initial state. The proof uses the relational fold theorem with
pointwise membership. On return use the same intermediate state and the
continuation law. On a stopped or raised path propagate that outcome.
A scope must supply its own membership law. Derive nonemptiness from the
sample for these handlers. No completeness claim follows from sampling.
Provide the pure syntax, capability instances and executable interpreter
through the Exec facade. Keep theorem dependencies in the full facade.

## Validation

Public examples must compare the mathematical result to an independent
description. A shared nondeterministic bit used twice must stay equal.
A nested frame restores its entry state on a caught exit. An outer change
survives that restoration and a subsequent change stays outside the frame.
Check an escaping exit with retained effects and a gap in one alternative.
Demonstrate interleaving by passing a write callback into a producer with
an independent read vocabulary. Check that the consumer can stop before
a later fault and that collecting first sees the fault. Reuse one program
for the two interpreters. Prove the sample belongs to the allowed set.

Extend package inventory, privacy, dependency and axiom checks. Keep
the core independent of engine modules and keep N1 examples passing.
Run the PR suite and locked verdict. No SQL predictions change in N2.
