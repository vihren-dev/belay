# N4 — Query production and INSERT SELECT

Technical specification for [ADR 0037](../adr/adr-0037-nondeterministic-execution.md)
D5A–F, D6, D7 and D14. In progress from 2026-12-26.

## Producer

Query/Eval/Production owns the producer, source failures and row orders.
Query/Eval/ProductionLaws relates ordering to the independent ranked
meaning. Mutation/Writes/InsertProductionLaws retains the scan and
empty-input laws used by existing INSERT proofs.
A producer emits one concrete row at a time and can end successfully,
raise a source error or encounter a support gap. Express emission and
control with the scoped effects of N2. Each emission gives the consumer
a chance to stop. A trace contains only demanded effects. Computing an
immutable description of future rows is safe if a stop hides all their
effects, including faults and gaps.

Bind parameters and resolve reads against the statement image. For a
successful flat block with a stable source and deterministic expressions,
group records by ordering key before applying the window. Choose within
each rank, skip OFFSET rows, keep at most LIMIT and project the chosen
records. Equal keys can have different projected values. Preserve duplicate
multiplicities. Use the existing rank and window definitions. A choice of
one row from a tie needs only distinct candidates at that position.
Do not enumerate permutations of a discarded suffix. Sampling uses
one legal order without building the other results.

For each fixed source and fixed upstream certificate, prove both
directions between complete successful production and arrangements of
the corresponding ranked window meaning. State the absence of faults,
stable reads and full demand in the bridge. Distinguish this conditional
law from coverage of the upstream certificates. Where SQLite restricts
the producer, such as a scan with known access orders, prove inclusion
and test those orders against native plans. Audit scalar, aggregate,
compound and nested choices before treating a run as deterministic.
A singleton result after a window gives no information about ties before it.
Preserve existing supported paths with their evidence. Record any uncovered
family as a gap and report capability effects.

## Consumer and execution

Mutation owns writing one row, conflict handling and the decision to stop.
Execution owns the statement frame and commits the resulting connection.
Use the existing collection decision for self-reads and rules. Buffered
execution drains the producer before replay. A source fault then precedes
every write. Streaming execution interleaves demand with writes. A terminal
conflict prevents a later source fault. An ignored conflict resumes demand.
Exercise statement rollback and retained writes separately. Preserve the
branch's counters, returned rows, pending transaction and connection state
through the existing transition laws. Check transfer eligibility and rule
support for each branch.

Keep the sample and alternative executions together with any incomplete
coverage. A gap on one path cannot discard completed siblings. Change the
all-or-nothing conversion in StatementExecution.ofAlternatives and its
callers. Propagate gaps through the host adapter and universal rules.
An actual witness can establish membership despite a gap. Exclusion,
uniqueness and total correctness require adequate coverage. Check that the
external consumer remains conservative until the N5 checker migration.

## Acceptance

Use the opening SQL in ADR 0037 with and without the descending index.
Prove that the two successful final reads are 10 and 20, and exclude 30.
Compare SQLite 3.51.0 with the model on tied boundaries, duplicates,
offsets, empty windows, successive reads and self-copy. Compare small
ranked windows exhaustively with enumeration. Check a streamed conflict
before a later source fault, buffered failure, IGNORE, FAIL, ABORT,
rollback, a retained successful sibling and a gap. Include a large tie
with LIMIT 1 to detect factorial work. Retain the N1–N3 examples, run
model and surface checks, audit dependencies and axioms, and run the
locked verdict.
