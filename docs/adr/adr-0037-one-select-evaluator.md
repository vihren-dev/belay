# ADR 0037: One evaluator for the output of a SELECT statement

Date: 2026-12-08. Status: PROPOSED. It needs the owner's acceptance before any work starts.
Audience: designers and reviewers.
Evidence (local analysis, not evidence in the sense of ADR 0011): three pilots on the frozen
corpora at the tip of pull request 533. Their results are in two comments on
[issue 544](https://github.com/vihren-dev/belay/issues/544):
[pilot 1](https://github.com/vihren-dev/belay/issues/544#issuecomment-7511779736) and
[pilots 2 and 3](https://github.com/vihren-dev/belay/issues/544#issuecomment-7518485336).
The experiment code is a local change and is not in a pull request.
Related: [issue 544](https://github.com/vihren-dev/belay/issues/544), proposal 1, which the
owner selected on 2026-12-08;
[issue 534](https://github.com/vihren-dev/belay/issues/534) (the dispatcher keeps the block
evaluator without the order test);
[issue 494](https://github.com/vihren-dev/belay/issues/494),
[issue 528](https://github.com/vihren-dev/belay/issues/528),
[issue 530](https://github.com/vihren-dev/belay/issues/530),
[issue 531](https://github.com/vihren-dev/belay/issues/531),
[issue 538](https://github.com/vihren-dev/belay/issues/538);
[ADR 0035](adr-0035-composable-bag-results.md) D5, D6, D9, D10 and D11;
[ADR 0011](adr-0011-product-trust-and-development-integrity.md); the
[simplification goal](../development/lean-simplification-goal.md).

## Overview

After slices 3 and 4 of ADR 0035, two evaluators can give the output of a SELECT statement.
The *block evaluator* is the evaluator from before ADR 0035: it runs each subquery through
`Query.subqueryRun` and records certainty flags. The *linked run* of ADR 0035 runs a tree of
occurrences with a certificate, and the meaning of a nested statement is defined on that
tree. A dispatcher (`Query.nestedAnswer`) selects one of them for each statement by five
tests. Three findings of the external reviews are errors of this selection, not of an
evaluator (issues 494, 528 and 534).

This ADR removes the selection. The rows of each SELECT output come from the linked run. A
short list of output rules, each on data of the linked run, says when the rows are exact,
when the model lists the results, and when the output is a permitted sample. Each rule gets a
law against the meaning.

The pilots show that this is feasible without a change of a verdict. On 3,916 SELECT
positions the pilot form of the rules gives the output of today in 3,901. The other 15 keep
the right rows in the linked run, and the rule that certifies them is missing. For 34 of the
3,901 the law of the rule needs a condition that the pilot did not test (D4).

The block evaluator stays in the model for write statements (D6). So the model has one
evaluator for SELECT outputs after this ADR, and not yet one evaluator in total.

## Context

### The selection of today

`Resolved.Query.outputOn` reads `Query.nestedAnswer`. The block evaluator gives the output
in five cases:

| Name here | Test | Side |
| --- | --- | --- |
| B1 | `Query.usesBlock`: no subqueries; or no structural children, plain subqueries, and no DISTINCT or no sources | Structural |
| B2 | A present run that passes `Query.readyWith`, and `Query.orderFixed` | Structural |
| B3 | The link gives no answer and has `onlyRanking` | Structural |
| B4 | `Query.plainScans` and no inherited aggregates | Expression |
| B5 | `old && fixed` in `ExpressionRoot.answer` | Expression |

No theorem connects `Query.orderFixed` to the meaning: no other file of `packages` names it.
`Query.meaning` is a case split on `Query.readerRoot?`. Both arms are linked meanings: the
meaning of a root with expression readers (`ExpressionRoot.meaning`), and the meaning of
a structural link (`LinkedRoot.meaning`). The two guards of `Query.readerRoot?` select the
arm. `Resolved.Query.permittedOn` and `Resolved.Query.possibleOn`
have one arm for each path.

`ExpressionRoot.run` already runs a root with no expression bodies and no inherited
aggregates as the structural tree. So one run function covers each linked statement, and
the two paths differ in the tests around the run.

### What the pilots measured

The population is each SELECT position that a case with the verdict AGREE reaches: 4,090
positions. 174 of them end with a preparation error before a query reaches an evaluator.
3,488 have one block. 428 are nested: they have subqueries, derived sources, views, CTEs or
compounds.

**Pilot 1 (one block).** The linked run gives the same rows at all 3,488 positions. 30
outputs change from a list to a permitted sample. The leaf listing rule (D3) restores all 30.

**Pilot 2 (nested, the five tests closed).** 328 of 428 outputs stay equal and 100 change. No
case gives DISAGREE.

| Change | Positions | Example |
| --- | ---: | --- |
| Exact rows to unmodeled | 70 | `SELECT d.a,d.b,u.a,u.b FROM (SELECT a,b FROM t) d JOIN u ON d.b=u.b` |
| Exact rows to a permitted sample | 24 | `SELECT k FROM t WHERE EXISTS (SELECT 1 FROM u WHERE u.x = t.k) ORDER BY k` |
| A list to a permitted sample | 2 | `SELECT 1 UNION ALL SELECT 2 LIMIT 1` |
| A list to unmodeled | 3 | `SELECT b FROM u EXCEPT SELECT 1 LIMIT 1 OFFSET 1` |
| A definite error to unmodeled | 1 | `SELECT 1 UNION SELECT abs(-9223372036854775808) LIMIT 1` |

At each of the 74 unmodeled positions the linked run itself gives the rows or the error
code of today. A test before the run declines the output: the structural readiness at a
join with a derived source (27), the total-read test (40), the expression readiness (3) and
the admission of an unordered window on a compound (4).

**Pilot 3 (the rules of D3 on linked data alone).** The rules call no function of the block
evaluator for the statement (`Query.runOn`, `Query.subqueryRun`, `Query.readyWith`). They
give the output of today at 3,488 of 3,488 one-block positions and at 413 of 428 nested
positions. No exact output differs from the output of today or from the native result.

**Two wrong variants.** The pilots found a wrong form of the certainty rule two times:

- Without a condition on the window, the rule of pilot 2 gave a wrong exact result at 3
  positions. For `SELECT b FROM u EXCEPT SELECT 1 LIMIT 1 OFFSET 1` on the rows `(1,'A')`,
  `(2,'b')`, `(2,'b')`, `(NULL,NULL)` it gave the exact row `(NULL)`. SQLite 3.51.0 returns
  `(2)`.
- Without the condition on fixed inputs, the rule of pilot 3 gave an exact result at 9
  positions where the output of today is a permitted sample. For
  `SELECT x FROM (SELECT x FROM t LIMIT 2)` on the rows 1, 2, 3, 4 it gave the exact rows
  `(1)`, `(2)`. SQLite 3.51.0 returns `(4)`, `(3)` with
  `PRAGMA reverse_unordered_selects=ON`.

The conformance check does not find all of these. The 9 positions of the second variant
pass it, and 2 further positions of the first variant, where SQLite chose the sample, pass
it too: the frozen native result is the sample (issue 495). Only a law against the meaning
excludes them.

## Decision

### D1. One run

The rows and the error of each SELECT output come from one function: the run of the root
that `Query.linkReaders?` gives, with the sample certificate (`ExpressionRoot.run`). For a
statement with one block this run is the block step `Query.run` on the rows of its sources.
`Query.run` stays: it is the step of an ordinary block, and the linked run calls it for each
occurrence of such a block that reaches evaluation. A compound has its own step
(`Compound.runOccurrences`).

These declarations are deleted with their laws: `Query.nestedAnswer`, `Query.usesBlock`,
`Query.orderFixed`, `Query.linkedAnswer`, `Query.structuralAnswer`, the two early exits of
`ExpressionRoot.answer`, the two guards of `Query.readerRoot?`, and the block arms of
`Resolved.Query.permittedOn` and `Resolved.Query.possibleOn`. By the rule on replaced code,
no alias and no fallback stays.

The sample does not change. At each measured position with a successful output, the linked
run with the sample certificate gives the rows of today in execution order. For an error the
output is the primary code, and the internal groups of the run are discarded: the linked
run of the windowed compound error of D4 holds the row `(1)`, and its output has no rows.

### D2. One meaning

`Query.meaning` is the meaning of the root that `Query.linkReaders?` gives
(`ExpressionRoot.meaning`, which reads the structural tree for a root with no expression
bodies and no inherited aggregates). A statement without a link has no rankings. The guards
of `Query.readerRoot?` are deleted. For a statement with one block and no subqueries, a law
states that this meaning is `Query.meaningOn` of the block on its source rows, which binds
the window before the block meaning reads it; a statement whose window does not bind is a
separate case of the law. The laws about one block keep their statements through that law.

### D3. Output rules on the linked run

The output of a SELECT statement is the first of these that applies. Each rule reads only
the linked run and block steps on rows that the linked run supplies.

1. **A definite error or exact rows by the structural link**, as today, only for a root
   with no expression bodies and no inherited aggregates. A definite error: the linked
   readiness gives a definite failure and the admission test passes. Exact rows: the
   readiness gives a successful end, the admission test passes, the sample run succeeds,
   and the link has one ranking (`onlyRanking`). A root with expression readers gets
   exact rows from a listing of rule 2 with one member (`Output.ofResults` gives the rows
   of a singleton listing) or from rule 5.
2. **A list by the expression lister** (`ExpressionRoot.listings`), as today.
3. **Leaf listing.** Only for a statement with one block and no subqueries whose run
   succeeds: when the bound query is listable (`Query.listableOn`) on its source rows, the
   list of `Query.possibleResults`. This is the listing of today. The rule does not apply
   to a root with children: the rows of a child are one sample of its results.
4. **Compound window listing.** For a structural compound root with a successful linked
   readiness, admitted children and a bound window: when each operand has one fixed
   ranking and the set operators have fixed representatives (`certainCompoundRows`), the
   list of `Ranked.windowResults` on the combined rows.
5. **Rule L: exact rows or a definite error.** All of these hold:
   - the bound window of the root has no LIMIT and zero OFFSET;
   - each subquery has no aggregate, GROUP BY or DISTINCT (`Query.ignoresRowOrder`), and
     the root has none or is listable on its linked rows;
   - no fallible call is in a position that `subqueriesPlain` forbids;
   - each block that the run reaches has a definite readiness on its linked rows;
   - each input that a parent observes is fixed: each structural child of an ordinary
     root has one ranking; a compound root has one ranking as a whole, with its
     set-operation representatives; and each expression body is fixed at each key that the
     parent reads;
   - for a root with expression readers, the choices that the run reaches extend to a
     table with an answer for each enclosing row (`ExpressionRoot.PermittedLevels`).
     Without this the meaning can be empty while each reached read succeeds.
6. **A permitted sample**, where the admission tests of today pass.
7. **Unmodeled.**

Rule L replaces B2 and B5. It does not use the uncovered-join test or the window admission
that decline positions of pilot 2. The pilot form of rule L also did not use the total-read
test, and it had no test for the last condition. So the last condition is open (D4).

**Each rule has a law against the meaning of D2.** For rules 1, 4 and 5 the law is: when
the rule gives exact rows or a list, the meaning has exactly those results. For an error
of rule 1 or rule 5: each valid certificate ends with that error. Rules 2 and 3 have such laws today
(`ExpressionRoot.mem_listings_iff`, `Query.mem_possibleResults_iff_blockMeaning`). A rule
without its law does not enter the product. This is stricter than today, where B2 has no
law, and the two wrong variants of the Context are the reason.

### D4. The 15 positions that rule L does not certify

| Class | Positions | Example |
| --- | ---: | --- |
| Exact rows to a permitted sample | 8 | `SELECT (SELECT min(x) FROM t6), (SELECT max(x) FROM t6)` |
| Exact rows to unmodeled | 6 | `SELECT b, b IN (SELECT b FROM v), (SELECT max(b) FROM v) FROM t ORDER BY b` |
| A definite error to unmodeled | 1 | `SELECT 1 UNION SELECT abs(-9223372036854775808) LIMIT 1` |

14 have a subquery with an aggregate, GROUP BY or DISTINCT. The condition
`Query.ignoresRowOrder` of rule L is syntactic and refuses each such subquery. On the rows
of these 14 positions, what the parent observes of the subquery is fixed. That is weaker
than one result of the subquery: in
`SELECT EXISTS (SELECT DISTINCT +c AS k, max(n) FROM s GROUP BY 1,g ORDER BY +c COLLATE BINARY)`
the DISTINCT can keep `A` or `a`, and EXISTS reads only that a row exists. In general an
aggregate can read the order: `max` over values that tie under the comparison returns the
member that SQLite reads first (ADR 0035). The last position is an error under `LIMIT 1`,
which the window condition refuses.

**The total-read condition.** The pilot form of rule L certified 34 positions where the
total-read test of today declines (issue 530), for example
`SELECT b,(SELECT x FROM (SELECT t.b AS x)) FROM t ORDER BY b`. The meaning of today needs
an answer for each enclosing row, also for rows that the statement does not read. So the
law of rule L needs the last condition of D3 at these positions. Two ways give it: a test
that finds the extension where the total-read test does not, or the correction of issue
530 in the meaning, so that the meaning asks only for the rows that the statement reads.
This ADR does not select one; stage 1 selects it with a measurement.

The first stage (D7) extends rule L for these positions before any output changes: a
subquery block with an aggregate, GROUP BY or DISTINCT passes when the observation of its
parent is fixed (the test of `ExpressionBody.fixed` for an expression body, one ranking
for a structural child), and a definite error passes under a window when each certificate
reaches it. The extension is measured as in pilot 3 and gets the law of D3. A position
that the final rule does not certify is a lost exact output, and D5 applies. In the
population of the pilots that is at most 49 positions: the 15 of the table and the 34 of
the total-read condition. The pilots measured only cases with the verdict AGREE; the count
for all reached SELECT positions of the frozen corpora is open until stage 1.

### D5. Stability

This replaces the Stability rule of ADR 0035 D10 for the work of this ADR.

- The rows of the sample do not change.
- No verdict of a frozen corpus changes. A DISAGREE stops the stage for an owner decision.
- The public output of each reached SELECT position of the frozen corpora is compared with
  the output before the stage. An output can become more exact. An exact output or a list
  that becomes a permitted sample or unmodeled needs an owner decision for that position,
  with its SQL, rows and both outputs.
- `integrity/judge.lock.json` does not change. The work has no judge pull request.

### D6. Scope: write statements keep the block evaluator

`INSERT … SELECT`, subqueries in UPDATE, DELETE and `INSERT … VALUES`, and trigger programs
read their queries through `statementContext`, `subqueryContext` and `Query.subqueryRun`.
They keep these functions, their certainty flags and their refusals (ADR 0035 D5 and "Not
decided here"). An issue records this limit when the ADR is accepted.

`Expr.evaluate` keeps the fields `SubqueryRun.firstCertain` and `rowsCertain`. The linked
run sets both to true, and its certainty comes from the rules of D3.

The level contexts and the fuel of the expression run stay. Proposal 2 of issue 544 (a tree
representation) can remove them, and it is not decided.

### D7. Stages

Each stage ends with the checks of a slice (`just test-full`, `just verdict`) and the
comparison of D5.

1. **The output function and its measurement.** A new function gives the output of D3,
   with the extension of D4, next to the dispatcher of today. A Nix check compares the two
   outputs at each reached SELECT position of the frozen corpora and lists each difference.
   Its inputs are the model build and the `inputs` derivation of `integrity/judge.nix`
   (the corpora without the recorded answers, ADR 0011), so Nix reuses its result while
   neither changes. It is in no schedule of its own.
   The stage stops for the owner decisions of D5. No product output changes in this stage.
2. **The laws** of rules 1, 4 and 5 (D3), and the meaning of D2 with its law for one block.
3. **The switch.** `Resolved.Query.outputOn`, `permittedOn`, `possibleOn` and the program
   rules read the new function. The declarations of D1 and the comparison test of stage 1
   are deleted. The laws that name them are restated or deleted.
4. **The record.** Line counts and capability effects go to the simplification goal, and
   issues 534, 528, 530 and 531 are checked against the new outputs and closed or updated.

### D8. Cost and line effect

- **Reach of the switch.** 74 Lean files of `packages` name the dispatch vocabulary
  (`runOn`, `readyWith`, `permittedOn`, `possibleOn`, `nestedAnswer`), 19 of them in the
  public package `belay`. The 74 files have 160 theorem declarations. 37 test files name the
  vocabulary too.
- **New proofs.** The law of rule L is the largest new proof. Its conditions reuse tests
  that have laws for the permitted sample (`LinkedRoot.sound`, `LinkedRoot.complete`,
  `ExpressionBody.fixed`). The law for one block of D2 and the law of rule 4 are the other
  two.
- **No estimate of lines.** The estimates of ADR 0035 D13 for slices 3 and 4 were 6 to 10
  times too low. This ADR gives no number. Stage 1 adds code, and stage 3 removes the
  dispatcher, its agreement laws and the second arms. Each stage records its count. The
  expected net effect on the line count is small. The gain is one path: an error of
  selection, as in issues 494, 528 and 534, has no place to occur.
- **Run time.** The linked run of a statement with one block does the work of the block
  step plus the link. The pilot did not measure the time. Stage 1 measures the corpus
  replay time before the switch, and a slowdown above 10% stops the stage for a decision.

## Consequences

- The output of a SELECT statement has one source, and each exact output and each list has
  a law against the meaning.
- `Query.meaning` has one definition for each statement shape.
- The block evaluator with its flags stays for writes. A reader of the code still finds two
  ways to run a subquery until a later decision moves the writes.
- Claims of users that name `nestedAnswer` or the dispatch premises change. The project has
  no users, so the laws are restated without a compatibility path.
- The accepted losses of ADR 0035 (issues 530, 531, the fix of issue 494) can change,
  because the conditions of rule L differ from the tests of today. Stage 1 lists each such
  position as a gain or a loss.

## Alternatives considered

**Keep the certainty test on the present run.** Rule L of pilot 2 reads `Query.readyWith`
and `Query.orderFixed` on the run of the block evaluator and restores 95 of 100 outputs. The
block evaluator then stays as a test for each SELECT, so the model keeps two evaluators and
the selection moves into a rule. No law connects that test to the meaning.

**Close the five tests and accept the changes.** 74 modeled outputs of the frozen corpora
become unmodeled (70 exact row results, 3 lists and 1 definite error) and 26 become weaker.
A join with a derived source is a common shape.

**Order the dispatcher better and keep both paths.** Two external reviews found statements
that the selection sent to the wrong path. A proof that the two evaluators agree where both
answer is a larger theorem than the laws of D3, and it keeps both code paths.

**Move the writes in the same ADR.** The writes read the order of a query through their
own rules (`Resolved.Query.productions`, `Table.accessOrders`), which ADR 0035 left
undecided. The pilots measured no write.

**The tree representation first (proposal 2 of issue 544).** It removes the level contexts
and can make the laws shorter. It has no pilot, and it does not remove the selection.

## Not decided here

- Proposals 2, 3 and 4 of issue 544.
- The writes (D6).
- The judge change of issue 538, option (b). It reads the meaning and the finders, not the
  dispatcher, so it does not depend on this ADR.
- Slice 5 of ADR 0035.

## Owner decisions

Open:

1. **Accept this ADR**, or change it.
2. **The law requirement of D3.** Recommended: a rule enters the product only with its
   law. The other option lands the rules after stage 1 on the measurement alone and proves
   the laws later. It is faster, and it accepts the risk that the two wrong variants show:
   `SELECT x FROM (SELECT x FROM t LIMIT 2)` passed each conformance check with the exact
   rows `(1)`, `(2)`.
3. **The positions of D4.** Recommended: extend rule L in stage 1, select the way for the
   total-read condition there, and decide on each position that stays, with its
   measurement. The other option accepts the 15 of the table now: 8 exact outputs become a
   permitted sample with the same rows, 6 become unmodeled, and 1 error becomes unmodeled.
   The 34 positions of the total-read condition stay open in both options.
4. **The order against stack 508.** Recommended: merge the stack of ADR 0035 first and do
   this work on `main`. The other option holds the stack until stage 3.
