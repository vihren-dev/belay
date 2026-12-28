# Belay Foundations v1 · production acceptance suite

Apply to the [production deliverables](implementation.md). S1–S7 refer to
the [frozen contract](semantics-v1.1.md). Each check below is required.
The earlier trials supply fixtures and comparison data. Repeat the checks
in the production package. Keep executable examples under explicit timeouts.

## A1 · execution and proof surface · S1

Use an interface with Boolean and natural answers. Ask a Boolean twice,
branch on it and ask for an unbounded Nat on one branch. Exercise a gap
on the other. Prove the result for arbitrary worlds using query and bind
laws alone. Test concrete evaluation and unchanged gap propagation.
Check left identity, right identity and associativity through LawfulMonad.
The execution-only consumer must compile without Contract or any finder.

## A2a · base contracts · S2

Use the same allowed clocks 10 and 11 for two programs. Both admit each
time with at least one valid world. The second can choose either answer
internally at each clock. No prior observation is assumed.

Prove a proposed contract allowing both clocks but extending only 10
cannot satisfy extendsEnv. Test conflicting shared constraints and a
compatible product.

## A2b · quantifiers · S2, S6

Use the A2a examples and a constant program. Check every cell.

| Program | Possible 10 | Robustly possible 10 | Internal variation | Always 10 |
| --- | --- | --- | --- | --- |
| Return the clock | Yes | No | No | No |
| Return an internal choice of 10 or 11 | Yes | Yes | Yes | No |
| Return 10 | Yes | Yes | No | Yes |

At clock 11 reject reply 10. Detect contradictory prior readings first.

## A3 · finite collections · S4

Compare list implementations against extensional specifications. Project
two distinct occurrences onto one key. Membership has one key and bag
count two. A map construction must specify conflict handling. Check
positive union, join and projection against Boolean and natural weights.
Verify pin consistency, invalid cycles and distinct occurrences with
equal values. Prove nested fold conservation and update equations.
Exhibit two equal membership summaries separated by deleting one
occurrence, then verify an adequate count summary for that update.

## A4 · identity and transactions · S3

- One unconstrained Boolean read twice admits 00 and 11. Two independent
  reservations admit all four pairs. Force them in reverse order.
- Repeat reservations in a traversal. Append an event without changing
  earlier names. Roll back then reserve again. No discarded name recurs.
- Write zero from 100 and throw. Plain catch observes zero, catch outside
  atomic sees 100, successful catch inside atomic retains zero. Exercise
  nested rollback, gap propagation and snapshot versus live reads.
- Reject wrong root, identity, kind and domain at the typed boundary.
  Test the ordinary API without access to a raw supply constructor.
- Vary internal reservations before one fixed external clock. An optional
  earlier input of the same kind must not shift a shared later slot.
  Check that receive leaves the internal supply unchanged.

## A5 · histories and verdicts · S5, S6

Keep world and successor paired. Distinguish an inconsistent prior from
an incompatible extension. Test all five propositions with nonempty
histories. A lost reply still advances state. Two histories with equal
visible projections but distinct future readings must remain distinguishable.
A reachable gap defeats total Always, yet unresolved conformance through
that gap cannot become a negative reply verdict.

Use the amendment cases. Reject initial relations
that drop a valid world or omit a declared external context. Distinguish
external and internal starting balances and retain origins across reset.
Test a gap in an earlier event. A later constant reply cannot prove
totality. Test robust possibility with and without another witness in
the same context. A gap-only prior stays unresolved. Independent evidence
can exclude the gap. A lost reply alone keeps a modeled error successor.

## A6 · deferred values and dependencies · S4

For both orders of [1,1,2] and [2,1,1], remove the head. Count is known
to be two. Filtering for one yields one and two respectively. Repeated
removal from empty leaves zero. A known count bypasses a saved gap,
while a pending head propagates it. Check agreement of multiple views
at the same index. Change a controlling read and verify invalidation,
then change an irrelevant read and prove the reuse condition.

## A7a · public laws · S1, S3, S7

Prove arbitrary-list warehouse conservation with public laws alone.
Use the plain App handler with no search, collection or tactic imports.
Test dependent query simplification, early exits and simulation from
related states on a partial handler. Prove a frame law for two separated
subfields and reject a false aliasing claim.

## A7b · optional automation · S7

Prove the identical A7a proposition in a separate module with scoped
automation. Test chosen binder names, witness generation, nested labels
after edits and early exits. Leave a nontrivial obligation visible and
finish it manually. Recheck that the A7a proof builds without Automation.

## A8 · exploration and proof handoff · S7

Check a seven-node tree at every split from zero to seven. Verify frontier
resumption, path reachability and coverage. Block an unbounded input,
then discharge the residual claim in Lean. Independently unblock with
external evidence. Include a gap, a completed mismatch and a pending
match together. Reject a fabricated witness against the original program.

Use a plain Program fixture to compare incremental and batch replay per
origin, including two starts in one world, convergence after reset,
zero budgets and earlier gaps.
Check the [finder requirements](verification.md) with these controls.

- Given x + y = 0 and y = 1, adding x = 5 yields exclusion or unknown,
  never a witness. Show that x = -1 retains the compatible explanation
  with a complete restriction procedure.
- Interrupt generation midway. Keep ungenerated alternatives recoverable.
  With sufficient global budget, park an over-limit first branch and find
  the one-node witness in its sibling. Resume to full reference coverage.
- Two samples 00 and 11 cover each bit separately. They cannot establish
  exclusion of 01 under an independent two-bit contract.

## A9 · integrated clients · S3–S7

Preserve the original protocol, its independent
direct enumeration and 30 original checks.
Translate API spellings as necessary and keep all observations unchanged.

- Warehouse starts at (3,0). Lost reservation of two leaves (1,2) and
  (3,0). Reading one leaves (1,2). Reading three then excludes all.
  Removing rollback must expose a conservation counterexample.
- Three cards have six orders. Top A leaves ABC and ACB. A lost draw
  leaves BC and CB. Top B leaves BC. Another peek of A is impossible.
  Check 36 pairs of successive shuffles and prove the shared-order law.
- Check every prefix, including empty, of both traces per client at
  budgets 0–12 for warehouse and 0–16 for cards. Compare 368 combinations
  before and after completion including successor identities. Prove
  incremental equivalence for arbitrary budget schedules. Retain all
  alternative successors after the first witness.
- Check the card simulation under its invariant. Exercise the two
  warehouse paths sharing the event-3 clock. Reject malformed evidence
  without changing the prior, and distinguish a valid contradiction.
- Under independent choices, three successful unit reservations from
  (3,0) can leave zero. A shuffle revealing A followed by another
  revealing B is possible. Check both witnesses against their original
  contracts. Using only the incomplete samples leaves unresolved work. Never
  accept exclusion from the sampled lists.

## A10 · resource safety · S7

Exercise node, generation, fan-out, elapsed-time and memory limits
individually. Interrupt before expansion, during answer generation and
before publication. Include an uncooperative worker. The supervising
process must survive, report unknown for interrupted work, retain a safe
restart point and reject late results. Resume or restart to the identical
origin-indexed result. Document the enforcement mechanism and measure
overshoot. A sampled memory watchdog alone fails the hard-limit gate.
Follow the [supervisor requirements](verification.md). Test a worker
that ignores cancellation, a memory burst between samples, a fabricated
verdict and a stale attempt. Kill the worker after partial output. Rebuild
the original prefix with identical external readings. Bound the checker
and verify a checker failure cannot publish success. Test refusal when
the required controller is unavailable.

## A11 · boundaries and cost

Audit direct imports and transitive closure against the [module map](modules.md).
Build individual consumers with no research paths or prebuilt project
artifacts. Audit public theorems for placeholders and extra axioms.
Allow the standard Lean proof dependencies propext, Quot.sound and
Classical.choice. Check external candidates before accepting conclusions.

Apply the [runtime trust audit](verification.md) to elaborated verdict
dependencies. A fixture with a clean theorem and a wrong implemented_by
replacement must fail the audit, including through a private helper.
Confirm an ordinary definition passes. Keep negative fixtures out of
shipping targets.

For comparable small cases use 1,000 nodes, 64 generated candidates per
expansion, fan-out 64, 30 seconds and 2 GiB per runtime test. Reproduce
the four-trace node counts, or explain any change with equivalent results.
The paired study recorded 77 visits with reuse and
151 from scratch. Report clean, warm and edited-module builds, peak
memory, first witness, closure, unresolved work and proof repair effort.
Those measurements are baselines. They establish no productivity target.

## Acceptance record

Record each check as passed, failed or untested with revision, command,
result and supporting proof or artifact. Release requires all checks to
pass. Reopen semantics only for a demonstrated conflict with the frozen
meaning. A missing implementation or performance regression belongs to
the relevant deliverable.
