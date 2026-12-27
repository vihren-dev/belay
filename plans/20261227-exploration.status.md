# Verified exploration status

Active from 2026-12-27. [Task](20261227-exploration.task.md) and
[migration gates](../docs/records/adr37-migration.md).

S0 starts at the approved specification. S4A awaits separate review.

## S0 provider

The 11 pinned Nix suites passed 829 tests with no skips. The locked
verdict retained the reference counts.

The reference is 2e20594e1fe0c915a993afc38bcdb2562f271170.
RowSearch now dispatches a determined assignment as a concrete system.
RowReads and RowSearch count submitted payloads, whole-group resolution
attempts and ordinary step calls. These counts do not affect budgets.
MaterializationRuns checks the next copy and dispatch costs.
ExplorationDifferential compares paired histories after each prefix
of 128 seeded programs and checks a deliberately lost dependency.
The external consumer owns recording identities and timing comparisons.

## S1 representation laws

The eight selected Nix suites passed 449 tests with no skips. The
locked verdict matched S0.

Belay.Core.Symbolic interprets independent components as a product of
changes and frontiers as unions. It proves witness membership under
stability, reordering under commutation, removal of identity components,
exact regrouping and restriction through a suffix that preserves and reflects the
observation. These are conditional laws. SQLite must establish the premises
at use sites. The answer fold charges rejected attempts and distinguishes
consumer stops from exhaustion. Core/SymbolicExamples checks a correlated
pair and all three stop conditions. SQLite integration remains open.

## S1 SQLite reconstruction

The 11 pinned Nix suites passed 829 tests with no skips. The locked
verdict retained the S0 counts.

RowComponents and RowSearch retain independent permutations and support
joint finite layouts. RowComponentLaws relates completed expansion to
the product, proves disjoint reconstruction independent of order and
checks witness membership under the validity conditions. The surface
fixtures cover 36 joint choices, 12 equal pairs, four after fixing Alice,
a stale image, a refused expansion and two eight-row copies. General
dependency inference and transport proofs remain for later stages.

## S2 requests and interpretation

The nine pinned Nix suites passed 543 tests with no skips. The locked
verdict retained the S0 counts.

The allocator uses private sparse natural keys for supplied identities and
per-site counters. Both the operations and the read-back law need only
the Lean prelude.

Core Effects allocates invocation roots and nested questions. It gives
concrete membership, exact residual denotation for ordinary continuations,
replay validity and complete-log reproduction under handler laws. A
rollback example binds the original result, restores the stored cell and
asks a fresh question whose domain depends on the earlier result. SQLite
Values defines the typed domains and permits engine samples only.
Production, step scheduling and external replay integration remain open.

## S2 bounded order enumeration and SQLite replay

The nine pinned Nix suites passed 544 tests with no skips. The locked
verdict retained the S0 counts.

Bags.Orders streams permutations by index. The index proof establishes
coverage and the fold proof connects arbitrary consumers to the reference
list fold. Joint expansion now uses the checked collection. Small domains
include repeated values and the empty ordering. A thousand-row example
stops after the first or second order. RequestEvidence checks the producer's
current site, occurrence sequence, answer type, domain and fixed external
input. Recognition of production sites remains with the producer.

## S2 clock demand

The nine pinned Nix suites passed 544 tests with no skips. The locked
verdict retained the S0 counts.

Values.DateTime.StepClock allocates native step identities and keeps
a separate cache of once-only results. Demand checks inspect the actual
arguments, including the format of strftime. The date laws compare a
call directly with the ordinary evaluator and justify omitted time for
a fixed date. Integration with expression evaluation and row delivery
remains open.

## S2 timed projections

The nine pinned Nix suites passed 544 tests with no skips. The locked
verdict retained the S0 counts.

TimedRow skips unselected COALESCE and IIF branches. Projected AND
and OR evaluate both operands. The producer must account for constant
folding, branch instructions and fault order. The producer owns the schedule and annotation of cached
sites. StepExpressionLaws proves erasure on the clock-free path, including
the fault and step state. TimedRowExamples exercises a skipped step,
a delayed first use, shared storage, a fresh conversion, unavailable
readings and a skipped conditional. This is a projection primitive.
The statement evaluator still needs to supply production order and
handle exits and interrupted delivery.

## S3 frames and footprints

The nine pinned Nix suites passed 544 tests with no skips. The locked
verdict retained the S0 counts.

Core.Symbolic.Frame states the extraction and reconstruction law over
complete runs. It covers sequential composition, representative lifting
and fallback. Execution.Dispatch.Footprints checks location prerequisites
and compares layouts, bags, counts and individual physical keys. The
example exercises multiplicities, absence, stale and overlapping patches.
Application to the resolved plan and concrete dispatcher remains open.
FallbackLaws connects RowCandidate.fallback to ordinary calls, including
retained evidence on refusal, paired outputs and successors, and the
conditions for exact coverage.

## S3 SELECT dependencies

The ten pinned Nix suites passed 787 tests with no skips. The locked
verdict retained the S0 counts.

Query.Eval.Dependencies collects the source reads of the complete query
index. Query.Steps.DependencyLaws proves agreement for execution, possible
results and permission. Execution.Dispatch.QueryFootprint maps current
reads to physical tables. An unrelated nested query can keep both copies.
A nested read of either copy still needs ordinary expansion. The map from
system frames to lookup agreement remains a separate proof obligation.

## S2 projection delivery

The nine pinned Nix suites passed 544 tests with no skips. The locked
verdict retained the S0 counts.

Query.Eval.StepDelivery shares a step across projected columns, advances
after each streamed row and fully produces a buffer before exposing it.
StepDeliveryExamples checks skipped rows, missing evidence, early stops
and producer faults. The caller still supplies the resolved producer,
site schedule and arrival order. SQL integration remains open.

## S3 keyed INSERT SELECT

The ten pinned Nix suites passed 787 tests with no skips. The locked
verdict retained the S0 counts.

The ten pinned Nix suites passed 787 tests with no skips. The locked
verdict retained the S0 counts.

CorrelatedPoints reuses the query classifier for plain copies of one
physical key into a distinct, concrete table. RowSearch executes the
original INSERT on each restricted witness. ExplorationDifferential
checks complete small histories including a trigger and an eight-row
example where equality narrows 64 possibilities to eight, then one.
The full frame proof and materialization of multiple rows remain open.

## S2 resolved scan schedule

The nine pinned Nix suites passed 544 tests with no skips. The locked
verdict retained the S0 counts.

Query.stepProjection recognizes unsliced scans with total clock-free
filters. A stable expression site saves a date call on fixed parameters.
A column-dependent call uses the current step. StepDeliveryExamples and
TimedRowExamples cover both, including tagged integer AND and OR folding.
The caller supplies scan order. Other producers and checker wiring remain
open.

## S3 point restrictions

The nine pinned Nix suites passed 544 tests with no skips. The locked
verdict retained the S0 counts.

Bags.PointLaws and Execution.Dispatch.ProbeLaws prove that successful
counted probes partition all represented assignments at natural keys.
After a successful probe at key.toNat, the physical rows at the original
integer key agree across residual permutations, even for a negative key.
Refusal makes no claim of completion.

## S3 query frame substitution

Catalog.AppendTableLaws and Query.Eval.ScanFrameLaws establish lookup
agreement through the real scan frame. Execution.Dispatch.QueryFrameLaws
relates resolved footprints to that agreement and proves exact substitution
in statementRun and finish for a fixed target and connection. The following
sections cover preparation and local publication.

## S3 query targets

QueryTargetLaws proves that a SELECT preserves the target state on
success and failure. Two targets with matching counters and agreeing
scan inputs have equal outputs. For a focused slot that can be replaced
by itself, a completed plan without a private edit preserves both
database versions while updating settings and trigger bindings.

## S3 installed images

Schemas.mapWithId transforms MAIN, TEMP and every attachment in a single
pass. SchemaFamilyExamples checks nonconsecutive slots. FocusLaws relates
the transformed images to catalog resolution and slot lookup. InstallLaws
proves local read publication commutes with installation for corresponding
successors under the stated file, snapshot or lock conditions.

## S3 preparation

ActiveProgramLaws equates selected direct and prepared calls with actual
plan execution. PrepareLayoutLaws proves that a selected program stays
the same after installing alternative row layouts, including automatic
recompilation. The resulting handle carries the corresponding layouts.

## S3 SELECT attempts

ReadAttemptLaws connects the projection of ordinary query attempts to
row installation. With a ready run, known inputs, valid slots, successful
focus and agreeing scan frames, the same answer or gap accompanies the
corresponding connection. Global checks and private edits are excluded.
ReadSessionLaws applies this under journal admission and local publication.

## S3 recorded calls

SessionStep.recordedCall is the shared direct and prepared call used by
RowSearch. ReadSessionLaws proves that a single observed query reply and
the corresponding successor commute with installation given journal
admission, unchanged clock inputs, matching schema observations and
local publication. It does not cover busy or blocked operations.

## S3 finite rebuilds

The ten pinned Nix suites passed 787 tests with no skips. The locked
verdict retained the S0 counts.

Group equal replies only when each patch reconstructs the whole
single-handle successor, including main file images and counters.
Carry finite alternatives through disjoint inserts and catalog edits.
A changed context, failed relocation or possible dependence goes
through the ordinary evaluator with the original budget. Clock retention
is proved for ordinary plan results. The differential fixture compares
two rebuilds and checks refusal on a dependent write or differing counters.
GroupLaws proves that grouping one recorded call on one system preserves
the complete set of reply and successor pairs and produces a well-formed
component. Transfer through older components remains separate work.

## S2 scan delivery

The nine pinned Nix suites passed 544 tests with no skips. The locked
verdict retained the S0 counts.

StreamScan uses the actual focused database, frame, counters, parameters
and producer-selected order. It retains partial delivery and reports a
whole observation only for a complete answer. The same read publication
function is used by the SELECT transfer laws. StreamScanExamples swaps a
clock-dependent row and a NULL, checks a missing second reading and a
host stop, and rejects duplicate or omitted occurrences. The caller still
owns order enumeration, journal admission and host cleanup.

## S3 independent SELECT through search

The nine pinned Nix suites passed 544 tests with no skips. The locked
verdict retained the S0 counts.

RowCandidate.search_read_exact proves equality of ordinary and shared
reply and successor pairs for a ready, admitted independent SELECT on a
well-formed nonempty product of permutation groups, with the explicit
focus, clock, counter, publication and witness conditions in the theorem.
It applies at every budget, including zero. The proof uses the same
expression and query semantics as ordinary calls. It does not claim
point reads, finite components, busy calls or unsupported queries.

## S3 point witness installation

The ten pinned Nix suites passed 787 tests with no skips. The locked
verdict retained the S0 counts.

RowGroup.probe now rebuilds the same joint patch as full expansion.
The earlier sequential replacement could move an updated handle and
file ahead of an unrelated peer. The two-file regression checks list
order and both physical row images. ProbeInstallLaws partitions the
original patches exactly by residual pools and lifts this to ordinary
systems for a single group. The result uses the original base for
reconstruction. Query result transfer remains a separate obligation.

## S3 point SELECT

The signed key for a recognized integer comparison is retained before
conversion to an assignment slot. PointSlotLaws connects this filter
to at most one matching row, identical for all residual permutations.
PointQueryLaws and PointFrameLaws establish ordinary query run and output
agreement for matching point reads with aligned row widths, without
requiring the entire source lists to be equal. The fixture varies both
selected and unrelated rows. Session publication and residual product
reconstruction are separate obligations.

## S3 residual probe candidates

Composition of installations preserves attachment, handle and file
order. For a single well-formed permutation group whose installation
of its own witness preserves the system, countProbes_pending proves
that the union of the returned candidates is exactly the original set,
even after switching bases and dropping determined components. Readback
of the installed rows uses preservation of empty tables under permutation.
This does not prove independence for a product of several groups.

## S3 point calls and search

PointAttemptLaws and PointTransferLaws share ordinary attempt and
publication proofs with independent reads. The point case needs
agreement on one matching source row or on absence. PointSearchLaws
connects the actual single-group search replies to ordinary calls when
each probe preserves its witness and execution commutes with residual
installations. Establishing these premises for all eligible plans and
extending dispatch to products remain separate work.

## S3 arbitrary probe position

The first classified group retains its original index. Enumerating
that group, installing each witness and filtering determined groups
preserves the full product under well-formedness and stability. The
search theorem uses these laws for any prefix and suffix when each
ordinary call commutes with the residual installations and preserves
the resulting product. It does not claim that every point plan has
these properties or that address disjointness implies independence.

## S3 CTAS production and publication

The nine pinned Nix suites passed 544 tests with no skips. The locked
verdict retained the S0 counts.

FreeCopyLaws relates the successful unordered sample to all ordinary
permitted arrangements. The ordinary listing can explicitly run out
of budget. PublishLayoutLaws proves that installation commutes with
file publication under matching live and saved MAIN images. The joint
replacement at the locations of an idle file-backed MAIN copy satisfies
these image conditions. The statement-level link through materialization
and the obligations for existing groups are still separate.

## S3 INSERT SELECT alternatives

InsertSourceLaws and RecordTransferLaws establish agreement for the
producer selected by INSERT SELECT. InsertFrameLaws transports every
ordinary rule-free outcome through an unrelated row installation.
InsertAttemptLaws links both ready attempts lists to the same original
alternatives, including failures, without classifying every order as a
free permutation. The publication and incomplete cases remain separate.

## S3 finite products

StableStorageLaws proves that rebuilding a valid patch agrees with
installing it, including the shortcut for identical rows. FiniteProductLaws
splits a product at any component boundary. RowCandidate.group_exact
relates one grouped reply to ordinary output and successor pairs when
the prior layouts commute with every alternative. Discharging that
premise for concrete writes and linking the dispatch guard remain open.

## S3 grouped INSERT SELECT

GroupedInsertLaws connects the executable dispatch checks to group_exact
for any budget. Successful migration without a rename retains the old
components. The grouped branch does one evaluation and keeps alternatives
paired with their resulting system. This theorem still assumes transfer
of each prior layout through the ordinary call.

## S3 materialization orders

The nine pinned Nix suites passed 544 tests with no skips. The locked
verdict retained the S0 counts.

ReassignedRowsLaws separates rowid admission from value admission for
fresh tables. MaterializeEffectLaws and MaterializeRunLaws connect each
permutation of the converted rows to an ordinary CTAS effect. Under the
stated focus, clock and eligibility assumptions, delayCopy_attempts
identifies the witness, locations and published alternatives or the
first incomplete attempt. Relating every resulting system to patch
installation remains separate.

## S3 write publication

WriteStepLaws distinguishes visible and saved transformations through
advanceRun. WritePublishLaws tracks the choice across every schema slot
on rollback. WriteFinishLaws proves ready_insertSelect_install for the
actual ready attempts with matching dependencies, preserving failures,
duplicates and order. The proof assumes no private edit or commit, no
rules and a patch missing the target. WriteIncompleteLaws extends this
to incomplete attempts and preserves the leading gap. Publication
to other handles remains separate.

## S3 full projections and counts

The nine pinned Nix suites passed 544 tests with no skips. The locked
verdict retained the S0 counts.

WholeBagLaws and WholeRankLaws preserve multiplicity and tied orders.
WholeReadLaws relates the ordinary results across payload permutations.
WholePayloadLaws and WholeFrameLaws connect that agreement to actual
installation and search_keyless_exact for a plain table lookup and
a well-formed successor under the stated read conditions. Sample
order can change. Permitted observations stay the same.

## S2 selected session scans

SqliteSystem.scanCall? uses the active direct or prepared program and
journal admission before reading. A host stop retains the delivered
prefix and allows cleanup without another clock reading. Missing input
returns no successor. This interface describes one supplied order.
Enumeration and the consumer protocol remain separate.

## S3 SQL transfer

ProbeSqlLaws derives residual point-read agreement from each probe's
SQL execution. WriteSessionLaws transports INSERT SELECT through the
journal and peer publication, then applies this to grouped search under
explicit target, scan and file agreement. GroupedInsertLaws now permits
the active handle to differ from the original one after compilation.
DelayedLayoutLaws and CopyStorageLaws connect fresh idle MAIN copies to
ordinary published attempts or an explicit initial gap. The storage law
requires freshness only at addressed images and distinct schema slots.
These conditional laws leave the dispatch checks and other write forms
to validate separately.

## S2 incremental scan requests

The nine pinned Nix suites passed 544 tests with no skips. The locked
verdict retained the S0 counts.

ScanInput exposes the producer occurrences before ordering. The typed
order question uses a different site from step clocks. ScanCursor.step
returns one row and a cursor, a terminal event or a fault. A demanded
clock retries only the current pure projection with that reading.
CursorOrderLaws covers order admission, multiplicity, site separation
and opening through concrete and relational interpreters. The existing
whole-scan path shares the input and order validation. Step-by-step
agreement and integration with public observations remain open.

## S3 point-source agreement

Query.InsertReads separates nested dependencies, raw table transfer
and source orders. Dependency agreement still implies this condition.
PointOrderLaws and Query.point_insertReads establish it for a rowid
filter with a common payload width and matching zero or one rows.
The same rule-free write proofs now accept either source argument.
The dispatch argument for a point write remains separate.

## S2 cursor interpretation

StepClockLaws, ExpressionDemandLaws and ProjectionDemandLaws prove
that a projection can depend only on the current step reading. A failed
lookup identifies exactly that question. CursorStepLaws
connect concrete and relational handlers to direct projection after any
filtered prefix, including ordinary faults, missing input, exhausted input,
step advancement and retained cached values. Each delivered row strictly
decreases the remaining input length.

## S3 keyed INSERT SELECT

The ten pinned Nix suites passed 787 tests with no skips. The locked
verdict retained the S0 counts.

InsertProbeLaws proves that the actual search collects exactly the
reported output and successor pairs when each probe continues once
and its retained assignments commute with that call. InsertSqlLaws
discharges the source agreement and execution parts for eligible rowid
reads through the existing write laws. ScanFrameLaws derives catalog
agreement for successful scans. The caller must establish the frame
conditions, including target isolation, file mirroring, valid retained
layouts and successful probes within budget.

## S3 plain write dependencies

WriteDependencies and WriteFootprint include the target, the nested
query index and destination images. The new path carries permutation
groups through an unrelated rule-free UPDATE or DELETE after checking
the successor. WriteAgreementLaws proves agreement on target and nested
reads. PlainWriteLaws transports ordinary runs and output, including
RETURNING and errors. Session publication is a separate obligation.
ExplorationDifferential checks disjoint writes at budget one and
dependent targets or nested reads that must leave coverage open.

## S2 aggregate streaming

StreamDeliveryLaws gives the equations of the ordinary streaming loop.
CursorFoldLaws proves that opening the cursor fixes one order for every
host limit and collecting concrete pulls reproduces that loop under
the same environment. The clock adapter preserves missing request IDs.
StreamScanExamples checks zero pulls, a deliberate one-row stop and a
missing second reading with the same prefix. Buffered delivery and
session cleanup require their own arguments.

## S3 plain write sessions

The ten pinned Nix suites passed 787 tests with no skips. The locked
verdict retained the S0 counts.

WriteFinishLaws and WriteSessionLaws share the ordinary finish and
publication arguments with INSERT SELECT. PlainAttemptsLaws transports
ready and unready UPDATE and DELETE attempts. For an idle session with
journal admission, a successful local scan, known clock and counters,
and a disjoint footprint respecting publication mirrors, the reported
pairs commute with the installation. This includes empty reports and
does not establish coverage of branches absent from those reports.

## S3 plain write search

PlainSearchLaws connects the executable clearance check to the ordinary
session theorem and the product of retained layouts. For a successful
singleton witness that passes the successor guard, search represents
exactly the reported reply and successor pairs under the stated session,
mirror and layout hypotheses. The theorem does not rule out unreported
branches on other inputs.

## S6 differential runner

ExplorationDifferential accepts a first seed and a positive program
count through Lean's run command. Higher seed bits vary peer reads,
transaction outcomes and repeated observations around the original
eight families. The default 128 cases must stay complete. The larger
comparison counts gaps separately and fails on the first mismatched
pair of trace and successor. Run the final comparison against the
integrated public calls before claiming S6.

## S3 indirect effects

WriteDependencies uses the existing finite write traversal for trigger
steps, REPLACE deletes and foreign key actions. The final independence
branch now also checks the schema of every reachable write and all
resolved scans before retaining a group. This is an extra restriction
on that branch. It does not license a new fast path for rule programs.
ExplorationDifferential follows a cascading DELETE through a TEMP trigger
that modifies a delayed copy. It compares all histories and distinguishes
the same key action without the trigger.

## S5 observation evidence

The nine pinned Nix suites passed 544 tests with no skips. The locked
verdict retained the S0 counts.

Core.Symbolic.Evidence tracks matching separately from discovery of two
distinct replies. Its validity relation uses a nonempty family of input
completions and common observations. The verdict laws use only observation
coverage. They do not assume that a matching successor survived.
EvidenceExamples checks the difference between clock uncertainty and
engine choice. Relating the summary to a whole history remains separate.

## S5 history invariant

History relates retained possibilities to the original prefix for every
completion. The generic advance law keeps the pre-filter observations
separate from matching successor states and conjoins incoming coverage
with each flag independently. The tests lose a state behind a shared
reply and check both later verdicts remain undecided without more evidence.

## S5 bounded retention

Selection folds projected executions once, recording matches even after
the last available state slot. Selection.collect_correct proves the
summary and both directions of retention when no matching state overflows.
Selection.Correct.history transports the two history guarantees through
this filter. HistoryExamples checks a zero budget, a late different answer
and two distinct successors behind one reply.

## S5 representative replies

Representatives permits a compact selection of executions for a fixed
recording. Preserve every matching successor, keep only genuine pairs
and account for all replies or show two distinct replies. Selecting
over this subset gives a correct summary of the full set. The laws
compose over a family of input states.

## S5 projected prefixes

The nine pinned Nix suites passed 544 tests with no skips. The locked
verdict retained the S0 counts.

Ranked.otherPrefix finds a different visible prefix without enumerating
orders. The laws justify both its witness and its negative result, assuming
a valid sample. The projection laws account for input rows becoming
indistinguishable. PairPrefixExamples covers empty and repeated ranks,
a stop inside a tie, exhaustion and a long deterministic prefix.

## S5 compact successors

Selection.Correct.compact lifts reply evidence and matching state
coverage through a slot interpretation. Every returned slot must have
a concrete witness. HistoryExamples checks retention of both orders
in one slot and the empty-slot counterexample.

## S5 bounded reply examples

For each ranked result and fixed successor, prefixExamples supplies at
most three distinct replies. The full prefix, projected through any
row mapping, has the same matching states and diversity evidence as
this selection. PairPrefixExamples checks matches outside the first two witnesses, exhaustion
before the requested length and a constant projection.

## S5 composition across compact inputs

Selection.check_slots joins per-slot transfers to the history before
this call. It justifies evidence for all original replies and the new
history for every storage limit. HistoryExamples applies it to two
possible inputs that issue the same reply and retain only one future.
Representatives.map_list preserves matching under an injective reply
encoding even if the wanted reply has a different result tag.

## S5 successful row observations

The nine pinned Nix suites passed 544 tests with no skips. The locked
verdict retained the S0 counts.

RowDelivery.examples and choices retain the exhaustion bit alongside
the projected prefix for a fixed successor. Their representation proofs
cover ranked rows and every listed alternative. RowDeliveryExamples
checks the limit at zero, exactly at the final row and beyond it,
including a projection that hides ordering differences. These laws
do not establish cleanup effects or justify order-dependent successors.

## S5 statement reply projections

ReplyProjection handles terminal errors without preceding rows,
completions and row deliveries. Its representation laws retain the
statement predicate when comparing sample witnesses with full
semantics. RowDeliveryExamples checks a projection ignoring counts
and verifies the gap distinction for predicate results.

## S5 projected SQLite search

RowSearch.select shares one storage limit across inputs. The expansion
law relates projected samples to RowSearch.Represents. select_history
lifts per-input history guarantees to the evidence and retained states
of the original history. It assumes well-formed successor candidates.
RowDeliveryExamples checks overflow, a later error, mismatches and gaps.

## S5 transfer to original executions

RowSearch.select_transfer derives evidence and successor history from
paired descriptor transfers over original inputs. Predicate samples are
sound for the predicate attached to the original input. Fallback proves
the transfer against reported executions and produces well-formed slots.
RowDeliveryExamples instantiates it at arbitrary budgets and limits.

## S5 frontier initialization and advancement

RowFrontier.start denotes exactly the supplied initial systems.
RowFrontier.check_history preserves the history invariant for each
verified transfer. RowDeliveryExamples checks a forbidden observation,
two possible futures, overflow and the prohibition on vacuous exclusion
after an inconsistent prefix.

## S5 connection observations

The nine pinned Nix suites passed 544 tests with no skips. The locked
verdict retained the S0 counts.

SqliteSystem.inspect reads counters, autocommit and pager transaction
states together. RowCandidate.inspect_eq proves agreement for every
represented system. ConnectionObservationExamples checks absent handles,
unknown counters, deferred transactions and an attached writer.

## S5 inspection histories

RowFrontier.inspect checks a projection of the handle state per slot.
The proof permits arbitrary original answers for unknown fields and
requires agreement for known fields. ConnectionObservationExamples
checks a missing counter, an independent autocommit observation and
the counter becoming unique after that observation.

## S5 correlated reply and inspection

RowSearch.joint attaches fields from the actual successor. Its expansion
law rules out combining a reply from one state with a probe from another.
RowDeliveryExamples checks crossed error and autocommit pairs and an
absent handle.

## S5 joint observation histories

RowFrontier.checkJoint_history combines the statement and probe
semantics at the same successor and environmental completion.
RowDeliveryExamples checks crossed fields are forbidden, missing
fields remain undecided and a complete match retains the correct state.

## S5 public starting assumptions

The ten pinned Nix suites passed 787 tests with no skips. The locked
verdict retained the S0 counts.

Belay.Sqlite.Exploration accepts one database, an existing system or a
nonempty list of alternatives. The state constructor and compact slots
are private. Successful initialization denotes exactly the given systems.
ExplorationStart checks identifier collisions, absent backing files,
initial counters and preservation of two alternatives.

## S5 downstream linking

Declare Core through its explicit module list. With a single default
root Lake classifies the shared object as a plugin and loads it after
the public surface, which now references the invocation allocator.
Preserve the library name and load Core as a shared dependency.

## S5 inspection through the public state

State.checkInspection reserves an invocation ID, checks the requested
fields and returns a restricted state. Prove definitive verdicts against
the original interaction and carry the invariant to the next call.
ExplorationStart checks branching, narrowing, duplicate IDs and the
first unresolved gap after losing a counter.

## S5 direct statements

State.check and State.checkDirect compare complete direct calls.
The public composition theorem assumes transfer and well-formed
successors for each reachable search. ExplorationStart compares the
Alice/Bob history with ordinary execution and checks a zero retention
bound. General dispatch discharge and operation-level budgets remain.

## S5 connection and prepared operations

prepareResult keeps the connection after SQL preparation errors.
Check open, close, prepare, complete prepared execution and idle
finalization through ordinary fallback. Prove the public history
theorems for any completion extending a partial report. ExplorationStart
covers failed preparation, reuse and execution after disposal.

## S5 joint checks through the public state

State.checkJoint matches the reply and the observed field from the same
successor. Lift checkJoint_history to a public composition theorem.
ExplorationStart rejects a pair made from two different executions and
withholds exclusion when a requested counter is unknown.

## S5 independent probe allowance

RowCandidate.search takes a separate allowance for point probes.
Count failed probe batches and keep concrete samples with a gap if
post-execution checks lose the layout. With zero retry allowance,
reuse the evaluated witness. ExplorationStart tests independent limits.

## S5 shared operation limits

The ten pinned Nix suites passed 787 tests with no skips. The locked
verdict retained the S0 counts.

Carry remaining branch and probe allowances between slots. Preserve
refused inputs with gaps. Generalize the selection theorem to different
input and output slot types and prove scheduling preserves the exact
input list. ExplorationStart checks zero, one and two dispatched
branches for two possible systems. A branch counts a dispatch, which
can itself describe multiple ordinary outcomes.
