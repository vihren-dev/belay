# N1 — Relations and observations for finite programs

Technical specification for [ADR 0037](../adr/adr-0037-nondeterministic-execution.md)
D2–D5 and D12. Proposed 2026-12-25. Implemented 2026-12-26. This milestone supplies reusable theory.
The application interface changes in N3.

## Package boundary

Create the local Lake package `belayCore` in `packages/belay-core`. Give it
a public `Belay.Core` root and `Belay.Core.Nondeterminism` concept. Its Exec
facade exports the predicate monad and its operational instances, plus execution types from N2 onward. The full
facade adds execution, preconditions, observations and laws. No engine imports, third-party packages or law dependencies in Exec.
Use Lean modules with explicit public imports. Restrict private imports
to the owning concept. Extend the concept and compiled dependency checks
to cover core, including through model imports.

Move the predicate monad to `Belay.ND`. Keep its exposed definition,
singleton pure, existential bind, inclusion and singleton certainty.
Move its generic extensionality, lawful monad, mapping, inclusion and
choice laws with it. Bags imports the public facades. Adjust qualified
references, imports and axiom checks. Keep the concrete bag quotient,
ranked result operations and query-specific witnesses in SQLite.

Require core from the model. Include the transitive dependency in Lake
manifests, independent Nix builds, runtime search paths and shared library
loads. Include sources in build identity, documentation and dependency
reports. Verify isolated consumers as well as root imports.

## Contract

Let S, E and G be the state, event and unsupported reason types. Commands
have a reply index X. All four data types are small Lean types. Allow
command families in Type 1. Use a finite free program over the family,
with return and request followed by a reply-indexed continuation.
This is the generic shape of a host interaction. It has no scoped
instructions. N2 interprets scopes internally.

An execution record pairs a list of events with an outcome. A return
carries an answer and a successor. Unsupported carries a reason. Divergence
has no returned value. Both stopped cases retain the known trace. The
engine chooses stable reasons and projects away incidental text. A step
specification supplies a predicate over these records for every state and
command, and a proof that each predicate has a witness. Lift a deterministic
step by singleton equality. This excludes empty intermediate steps, which
would otherwise silently remove a branch under bind.

Define execution inductively. Return emits no events and leaves state
unchanged. A returning step runs its continuation at the returned state
with that exact answer. Append its events to the front of the remainder.
A stopped step gives a stopped execution with the same prefix. Provide
elimination rules for return and request. Prove totality by structural
induction, choosing a step witness and using the continuation hypothesis
only in the returning case.

Provide bind and its exact execution law. Split at the first return of
the left program, or propagate its stopped execution. Induct on the left
program, using associativity of trace append. Prove unit and associativity,
and monotonicity of execution under pointwise step inclusion. Lift
deterministic steps with simplification laws that expose the unique
record without enumeration.

## Proof interface

Use one recursive transformer parameterized by whether divergence is
allowed. A return checks the postcondition on answer, trace and state.
At a request universally quantify over permitted step records. Prefix
the postcondition trace for a returning step. Reject unsupported and
handle divergence by the parameter. Expose total wp and liberal wlp.
Prove equivalence with universal quantification over the execution
relation in both directions by induction, then derive bind and consequence
rules. A precondition can capture the initial state for two-state claims.

Project returning executions to any observation. Supply return, state and
event projections. Use ND.Certain for agreement with a return witness.
Require all runs to return for total uniqueness. State separately when
a stopped branch precludes a total claim. Derive certainty of projections
from certainty of full successful results by mapping the singleton.

## Acceptance

Lean examples must use only the public core API. Exercise two possible
replies that produce different successors, reuse a choice in a later
command and prove that crossed pairs are impossible. Check trace order
and retained prefixes. Distinguish a singleton projection from multiple
states, and divergence from unsupported for both transformers. Include
a deterministic example solved by simplification. Check axiom closure
and preserve existing bag and SQLite examples. Run focused dependency
and package tests, then the PR suite and locked verdict. No SQL prediction
change is intended in N1.

## Transferring guarantees between state representations

For D12 a simulation relates two states at the start of each request.
Every concrete step must have an abstract step with the same events and
reply and a related successor. Match gaps to gaps and divergence to
divergence. A diagnostic may differ. Lift this condition to a complete
program, including continuations selected by the reply. Transfer both
precondition policies from abstract to concrete when the abstract
postcondition entails the concrete one for related successors.

Expose projected inclusion for arbitrary programs under a relation on
initial states. A projected guarantee must factor through that view.
Test an implementation with an extra state component, a branching host,
stopped prefixes and a strict inclusion. Include a two-state frame rule
whose continuation starts with the actual intermediate state.
