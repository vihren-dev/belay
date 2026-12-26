# N3 — Concrete replies and application executions

Technical specification for [ADR 0037](../adr/adr-0037-nondeterministic-execution.md)
D2–D5, D8 and D12. Proposed 2026-12-26. The adapter and reply rules land first. The host API migration follows. The initial SQLite adapter uses
the existing step evaluator and query meaning. N4 replaces production for
query-driven mutations. This specification gives the interface both must meet.

## From a descriptor to a reply

Keep `Model.Output` as evidence for one step. Introduce `Belay.Sqlite.Reply`
with rows in a concrete list, a completion with its count or an SQL error
with its code. The returned list is exactly one arrangement. Permission for
rows is `Model.Output.Permits` instantiated with the predicate of that
statement at its actual input context. This includes every arrangement of
a ranked result, the union for a listed choice and both the stored sample
and the additional query meaning for a predicate. Keep the corresponding
successor of each execution. Never use alternatives from a different state.

A modeled error continues with its own successor. An ended step stops the
branch. An unmodeled descriptor and an empty choice admit no concrete reply.
Treat them as gaps at the boundary. An empty ranked result permits one empty
list. Prove ordinary continued executions have a sample by following
`Output.ofStep` and the nonempty listing shape through execution alternatives.
Use `arrange_sampleRows` to show the chosen list is permitted, including
the explicit sample disjunct for a predicate. No global proof that the
predicate accepts the canonical sample is needed.

## Program meaning

Keep the small host syntax `Sql α`. Each statement continuation consumes
a Reply. Translate into N1's indexed command family with one statement
operation. A request carries its statement and bound values. The state
contains the clock, next statement index and full connection. Events retain
requests and observable replies. Preserve the final attempted request on
unsupported paths. Preserve the index convention on stops. Attach diagnostic
text separately from semantic equality.

Prove the step specification total by selecting the evaluator's first
execution and splitting the descriptor, including the terminal cases.
Give public introduction and elimination rules for concrete branches.
Prove agreement with N1 execution by induction on the host syntax, using
the same reply, trace prefix and successor in each direction. Expose reply
and state projections for existing reasoning that hides request syntax.
Retain validity for each successor by applying the existing execution law.
Prove that the default run is one permitted path by induction using sample
membership. Keep raw descriptors in the sample evidence needed by
`Run.returnsResult`, `Run.returnsLists` and single-statement claims.

Change `sendStatements`, `send`, runnable scripts, script calls, application
entries and stop-on-error helpers to give concrete replies. Retain
`allOk`. Keep `query` error-preserving and derive `queryBag` by mapping
successful rows to the quotient. Retain `single` and add a scalar helper
that distinguishes SQL failure from a missing scalar. Update session and
multi-handle calls to pass concrete replies. Derive query permission in
the schema plan's actual focused environment, including TEMP objects,
counters, handle and clock. Label sample enumerations accurately. A list
of descriptor paths cannot establish exhaustive coverage of the replies.

## Proofs and decisions

Use a common universal choice rule for step checks and success. Require
each ordered list of each allowed ranking. Prove equivalence with the
branch quantifier by decomposing Output.Permits and reconstructing its
witnesses. Prove the total transformer bridge to N1. Preserve liberal
correctness separately. Derive the sample consequence from membership.
A raw descriptor is never an extra continuation input.

Retain kernel decisions for listed choices using the existing universal
arrangement decision and bounded universal list traversal. For predicate
results separate classical reasoning from executable checks. Use
`Ranked.uniquePrefix_iff` at full length, equal arrangement lengths and
sample membership to certify deterministic shortcuts. A single rank
can still contain two different rows. Generalize SELECT and scalar laws
to every arrangement. Derive simpler rules for proven singletons and
order-insensitive consumers.

Full equivalence compares the semantic execution sets. Provide projected
equivalence for comparisons of different request syntax, including
response and state equivalence for migration rewrites. Preserve stopped
prefixes and the distinction between modeled errors and gaps. Prove bind
congruence by matching a branch on the other side and then matching
its continuation from related contexts. Require a continuation premise
when a projection forgets state. Keep sample equality out of these laws.

Replace refutations from unequal samples in the checker. A witnessed
observation on one side and proved exclusion on the other suffice.
Singleton proofs recover the deterministic case. Insufficient evidence
yields an inconclusive result. Preserve fast sample paths without enumerating
permutations. The descriptor-level conformance judge and external recording
protocol remain separate from application replies.

## Acceptance

Use Lean examples with two possible first rows, a host-selected insert
and a later read. Prove each allowed trace and rule out crossed states.
Cover ordered results, duplicates, ties, listed and predicate choices,
empty results, an empty choice, errors with retained writes, stopped
prefixes, shared state across handles and TEMP resolution. Test different
samples with equal permitted observations and equal samples with different
sets. Check the compiled refutation path as well as kernel proofs.

Update the public examples, API documentation, tactics, assertions and
callers together. Run the affected surface and conformance suites,
dependency and axiom checks, PR suite and locked verdict. Measure kernel
and elaboration costs of representative proofs. Keep N1 and N2 examples.
