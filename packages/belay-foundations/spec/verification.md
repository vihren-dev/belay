# Production verification requirements · F7, F9 and F10

This supplements the [implementation specification](implementation.md).
[Semantics v1.1](semantics-v1.1.md) governs all claims. A8–A11 in the
[acceptance suite](acceptance.md) exercise these requirements.

## F7 · coverage belongs to the claim

Fix the original contract, admitted origins, evidence, prefix, handler,
observation and claim before selecting a finder. All proofs and results
refer to these inputs. Never replace validity with membership in a test
list unless that list is the explicitly declared domain of the claim.

For a path P let support(P) be the original admitted origins satisfying
its evidence and branch constraints. For question q, a complete answer
collection must contain a exactly when some origin in support(P) answers
q with a. Each emitted child requires a proof of nonempty support.
Initial enumeration has the analogous obligation across starting states.
Keep origins tied to their external contexts and reachable gaps.

A finite representation can justify completeness in either of two ways.

- Establish exact enumeration of the relevant support.
- Prove a representation theorem for the claim. Every represented case
  has admissible support and every compatible origin is covered. Preserve
  the required observations, evidence, gaps and context quantifiers. For
  checkpoints prove preservation under every admitted continuation, or
  invalidate coverage and restart when extending beyond its proved scope.

Agreement separately on each question is insufficient. A single consistent
explanation must cover the whole demanded trace. For instance, samples
00 and 11 exhibit both answers to each bit but omit 01 and 10. A checked
sample may witness existence. Incomplete samples leave residual obligations
for exclusion, universality and any unrepresented contexts. A finite list
adapter must expose its exact scope or return blocked outside that scope.

## F7 · finder operations and interruption

The following operations describe observable behavior. Their Lean types
may index proofs by the original problem and current evidence.

| Operation | Required outcomes |
| --- | --- |
| Restrict a path by a validated answer | Consistent with a checked extension, inconsistent with a proof of empty support, or unknown with the restricted obligation |
| Generate answers incrementally | Yield an extendible answer and residual, finish with coverage proof, block with reason, or stop at a limit with resumable work |
| Check a candidate | Verify support, execution and observation against the original claim or leave it uncertified |

Reject malformed evidence before altering the prior. Valid additional
evidence restricts every path, including earlier results and gaps. A
well-formed contradiction can eliminate the last explanation. For an
undecided restriction, retain the constrained work separately from
certified satisfiable paths. Never publish an old witness under stronger
assumptions until it has been checked again. Reconsider blocked paths
when the missing evidence arrives.

A frontier accounts for every supported outcome through finished paths,
ready nodes, blocked work, undecided restrictions and suspended generation.
Each transition preserves that accounting per origin. Stage a partial
expansion privately with its parent or publish children together with
a proved residual covering the remainder. Do not double-count overlap.
Empty ready work is insufficient for a negative conclusion.

Use deterministic depth-first order among ready nodes. Charge one shared
unit per processed node, including an attempted expansion. Bound candidate
generation as performed, including rejected candidates. Bound fan-out by
distinct children. On a local generation or fan-out cap, park the remaining
work and visit ready siblings while global limits permit. Never retry an
unchanged capped node ahead of siblings. Resume its cursor or retry its
parent when the applicable limit or evidence changes. A global stop
preserves the full frontier or a safe restart point.

Prove split-node-budget resumption for fixed strategy, evidence and local
limits. Across changed limits or evidence require semantic equivalence to
fresh execution with the same final assumptions. Proof handoff includes
all remaining work. A model gap is a reachable outcome and retains its
effect on totality even if search finishes.

## F9 · supervised execution

The first hard-limit implementation targets Linux with delegated cgroup v2
memory control. The pure Lean library remains portable. When enforcement
is unavailable, report the unsupported capability before starting bounded
work. Other platforms may use the pure API or a separately validated
supervisor. Never downgrade a requested hard bound to sampling.

1. The caller registers a trusted client build and a worker entry point.
   The supervisor retains a bounded, versioned job description identifying
   the build, contract, starting inputs, session root, ordered events,
   evidence, observation, claim and limits. A client adapter reconstructs
   closures locally. Require reproducible reconstruction or reject the
   job. No cross-process serialization of Lean functions is assumed.
2. Keep the supervisor outside the job cgroup. Before executing client
   work, place the worker and its descendants under memory.max, disable
   swap for the group and enforce a monotonic wall deadline. Terminate
   the entire group on deadline or cancellation and collect exit and
   memory-event information. Refuse launch if required controls cannot
   be applied. Bound message sizes and supervisor buffering independently.
3. Tag output with job identity and attempt. Accept only complete messages
   from the active attempt. A worker supplies candidates, never final
   authority. Require successful completion and independent validation
   before committing a verdict. Discard output from killed, stale or
   failed attempts. Unknown results identify stage, cause, consumed work
   where available and the restart point.
4. The supervisor selects a trusted checker for the original job. Run
   expensive validation under enforced limits too. Validate a witness by
   replay and admissibility, or check a proof or coverage certificate for
   the exact proposition. Reject worker-supplied executable code. A failed
   or interrupted check yields no certified verdict.
5. Cooperative suspension may reuse a live in-memory checkpoint. After
   worker loss, reconstruct from the retained original inputs and prefix,
   including the original external readings. Do not read a new clock or
   assume a checkpoint inside the killed process survived. No durable
   storage or automatic retries are required.

## F10 · runtime trust

The kernel checks theorems about Lean definitions. Executable conclusions
also rely on the pinned compiler, runtime and checked entry points. Audit
both. Record the toolchain and trust assumptions with the release.

Inspect the elaborated declarations, dependencies and compiler attributes
of project-owned verdict paths, including private helpers, generated code,
client reconstruction and checkers. Reject implemented_by, extern, unsafe,
partial and unaudited opaque implementations on these paths. Review any
project compiler substitution for an applicable checked equality. An
uninspectable dependency fails the audit. Document the pinned Lean and Std
baseline separately. Host process plumbing may use platform facilities.
Keep this exception outside the computations that establish validity.
A source text search or an axiom report alone cannot enforce this boundary.
