# Membership check for permitted results: composability across clauses and functions

Created 2026-11-30. Audience: the team. Status: analysis.
It is input for a revision of [ADR 0035](../adr/adr-0035-composable-bag-results.md) on the
certificate evaluator and the membership check.

This record answers one question for ADR 0035 (PR #497): if the model does not list the
permitted results of a query, how well can it **check** that one given result is permitted, and
does the check compose across the clauses and functions of the modeled subset?

It is an analysis, not an implementation. The rules were tested by brute force on small random
cases with the scripts in
[`experiments/membership-check/`](../../experiments/membership-check/README.md); the section
[Scripts](#scripts) gives the script for each tested row. These are local results, not evidence
under ADR 0011. Statements that were only reasoned are marked "not tested" or "reasoned".

## Result in short

1. **A check with a certificate composes across every modeled clause and function.** A certificate
   is the list of the choices that were made. Given the choices, evaluation is deterministic, so the
   check is one evaluation and one comparison.
2. **An automatic check (no certificate from the client) composes across most clauses, not all.** A
   compact description of the permitted set exists that stays exact through WHERE, projection,
   scalar functions, `UNION ALL` (a size constraint of each operand stays over the parts of that
   operand), a join with a certain source, `LIMIT`, and scalar subqueries (2b). Membership in it
   is a flow problem, which is polynomial, with one exception: after a join with a certain source,
   a projection that drops the columns of the chosen row makes membership an exact-cover question
   (2d).
3. **Some steps end the compact description.** After them, a closed formula still decides membership
   when the step is the last hidden one, for the input family that table 2c names for the step.
   These steps are an aggregate, `DISTINCT`, `GROUP BY`, `IN`, `EXISTS`, `ORDER BY … LIMIT`,
   `INTERSECT` and `EXCEPT` over an uncertain input.
4. **Four shapes contain a known hard problem, and a fifth has no known efficient check (2d).** The
   reductions of the four are reasoned, not tested. For the fifth, a `sum` with double-class
   inputs, this record gives no reduction: it only found no structure that a check could use. A
   search works for small sizes; beyond that the client gives the certificate.
5. A manual proof is needed only for a claim about **all** databases (a symbolic database), or to
   show that a result is **not** permitted in a hard shape.

## Terms

- **Choice**: a step that can give more than one result for one input.
- **Certain**: a value with exactly one permitted result.
- **Visible choice**: the result itself shows which choice was made. Example: the rows that the
  outermost `LIMIT` kept.
- **Hidden choice**: a later step consumed the choice. Example:
  `SELECT count(*) FROM (SELECT x FROM t LIMIT 2) WHERE x > 5`; the two chosen rows are not in the
result.

### Where choices come from in the modeled subset

| Id | Step | The choice |
| --- | --- | --- |
| P1 | `LIMIT`/`OFFSET` over tied rows, or without ORDER BY | a sub-bag of fixed size of each cut tie group (at most two cut groups) |
| P2 | `DISTINCT` | one member of each class of rows that compare equal but differ (`1`/`1.0`, `'a'`/`'A'` under NOCASE) |
| P3 | `UNION`, `INTERSECT`, `EXCEPT` | the same, for each class |
| P4 | `group_concat`, `string_agg`, `json_group_array`, `json_group_object`, `sum`/`total`/`avg` with a double-class input (correction 2) | an arrangement of the rows of the group |
| P5 | `min`/`max` | one member of the class equal to the extremum |
| P6 | group row | one member for each grouping column whose values compare equal but differ |
| P7 | scalar subquery without a full order | one member of the first tie group of a permitted inner result (any row of it without ORDER BY); NULL when the inner result is empty |
| P8 | final row order | an arrangement inside each tie group (always visible) |

All scalar functions and operators of the model are deterministic, row by row. They add no choice.
The clock and the connection counters are fixed per statement in the model.

## Tool 1: check with a certificate

The client, or a search, names the choices. The tool evaluates the query with these choices and
compares.

| Choice | Certificate | Change to the present evaluator |
| --- | --- | --- |
| P1, P8 | an arrangement of the records inside each tie group | local: rearrange the list before the stable sort |
| P2, P3 | the kept member of each class | local: rearrange the operand list |
| P4, P5 | an arrangement of each group, per call | local, but one list feeds several readers today; independent choices need separate parameters |
| P6 | a row for each reader of the group row | a real change in `records` (one composite row for each reader) |
| P7 and every inner result (derived source, CTE, view, compound term, `IN`, `EXISTS`) | a permitted inner result for each subquery and distinct outer context, and for a scalar subquery the chosen first row; outer rows with equal values share it (ADR 0035 D5) | small: the seam exists (`EvalContext.subqueries`), and the evaluator builds it from the certificate |

Properties:

- It composes without conditions, because the meaning of a chain is "some intermediate value
  exists", and the certificate names it.
- Two theorems are needed: each valid certificate gives a permitted result (sound), and each
  permitted result has a certificate (complete). The second bounds the permitted results from
  the other side, as a listing theorem would, without a computed list.
- The sample is the evaluation with the default certificate.
- Limit: a certificate proves "permitted". It cannot prove "not permitted".

## Tool 2: automatic check

The tool finds the certificate. Three mechanisms, from cheap to expensive.

### 2a. Visible choices: read the certificate from the result

The outermost block's choices (P8, the outermost P1, P2, P3) are visible. The check is a bag
comparison and a size test. P4 is visible when the aggregate value can be decoded:

| Aggregate | Arrangement can be read from the value | Tested | Script |
| --- | --- | --- | --- |
| `json_group_array`, `json_group_object` | always: split the text at the commas outside strings and brackets, compare the items with the rendered inputs as bags (duplicate object members kept), and compare the text with the text of the replayed order. Parsing and comparing values is not enough: it accepts `[ 1 ]`, which the aggregate never gives. | yes, with a stand-in renderer | r18 |
| `jsonb_group_array`, `jsonb_group_object` | not analyzed | no | none |
| `group_concat`, `string_agg` | sufficient: the separator is constant and one character that no value contains; then split at it. "Constant, not empty and in no value" is not sufficient: `a`, `b` with `aa` gives `aaab`, whose first `aa` starts in a value. If not decodable: hard (see 2d) | yes | r18 |
| `sum`, `total`, `avg` with a double-class input | no | | |

### 2b. Hidden choices: a compact description of the permitted set

The description is a list of **parts**. A part is a bag of rows with a size interval: "any sub-bag
of these rows with between lo and hi rows". A certain bag is a part with lo = hi = its size. A pick
of one row is a part with lo = hi = 1. For parts of rows, membership of a candidate bag is a flow
problem (polynomial); when the parts share no rows it is linear.

The family needs two small extensions (a count of hidden rows for each part, one constraint on the
total size) and, for joins, parts whose elements are small bags of rows ("blocks"). This is the
*plain family*; `rules/common.py` defines it. `UNION ALL` of two descriptions that each have a
total-size constraint needs one constraint for each operand, over the parts of that operand (two
disjoint scopes); membership stays a flow.

| Clause applied to a described set | Result | Tested | Script |
| --- | --- | --- | --- |
| `LIMIT`/`OFFSET` without ORDER BY on a certain bag | exact, one part | yes | r01_02 (rule 1) |
| `ORDER BY … LIMIT … OFFSET` on a certain bag | exact, at most two cut parts | yes | r01_02 (rule 2) |
| WHERE | exact (with hidden rows) | yes | r03_05 (rule 3), r03_global_cex |
| Projection, scalar functions | exact; membership by flow | yes | r03_05 (rule 4) |
| `UNION ALL` | exact: the parts of both operands; a size constraint of each operand stays over the parts of that operand | yes | r03_05 (rules 5, 5b) |
| Join with a certain source (inner, left) | exact with blocks, a hidden row as an empty block; membership polynomial while all columns of the chosen row stay; after a projection that drops them, an exact-cover question (2d) | yes | r06 |
| `LIMIT` without ORDER BY over a described set | exact as a union of two descriptions; each further nested `LIMIT` can double the count | yes, one level | r08 |
| `DISTINCT` over a certain bag (P2) | exact: one part for each class | yes | r09_10 (rule 9) |
| Scalar subquery, not correlated (P7), over a certain inner result | exact as one alternative for each value that can come first: any inner row without ORDER BY, a row of the first tie group with ORDER BY, NULL for an empty inner result | yes | r13_14 (rule 13a) |
| Scalar subquery, correlated, in a result column or in WHERE | exact: one block part for each distinct outer context; the outer rows with equal values share the pick | yes | r13_14 (rule 13c) |
| `min`/`max` representative (P5), group row (P6) | one part for each group (pick of one member) | not tested; same shape as `DISTINCT` over a certain bag | none |

### 2c. Steps that end the description, with a closed formula

After these steps the permitted set has no compact description of the family. A formula still
decides membership of the step's output, in linear or polynomial time. So the automatic check works
when such a step is the **last hidden step**: its output is the result, or only visible choices
follow.

"One part of size k" is the input `(T, k, k)`: a chosen sub-bag of exactly k rows of a certain
bag T. "Plain family" is defined in 2b. A formula is shown only for the input family in its row.

| Step over an uncertain input | Input family | Formula for the permitted outputs | Tested | Script |
| --- | --- | --- | --- | --- |
| `count(*)`, `count(x)` | one part of size k; plain family | an interval | yes | r11 |
| `count(*)`, `count(x)` | block parts (2b, joins) | not an interval: a choice between a block of one row and a block of three rows gives 1 and 3, not 2 | yes, one case | r11 |
| `min`, `max` | one part of size k | counting test for each candidate | yes | r11 |
| `GROUP BY g` with `count(*)` | one part of size k | counts c_g with 1 ≤ c_g ≤ size of the group and Σ c_g = k | yes | r11 |
| `DISTINCT`, `GROUP BY` keys | one part of size k; several parts with hidden rows (flow) | a set K of classes with \|K\| ≤ k ≤ rows of these classes | yes | r09_10 (rule 10) |
| `x IN (…)`, `NOT IN` (with NULLs) | one part of size k | the chosen classes are fixed by the result; counting test | yes | r12 |
| `EXISTS` | plain family with hidden rows, without a global constraint | from the smallest and largest size | yes | r13_14 (rule 14) |
| `ORDER BY … LIMIT` | one part of size k; several parts with hidden rows (flow) | counting test on the keys of the rows left out | yes | r15 |
| `INTERSECT`, `EXCEPT` | one part of size k on one side, or on each side | counting test; dynamic program when both sides are uncertain | yes | r17 |
| decodable aggregates over a chosen sub-bag or picks | any | decode, then bag inclusion or matching | not tested | none |

For each of these steps there is also a cheap exact test for "the output is the same for every
choice". When it holds, the value is certain again and the composition continues as if no choice was
made. Example: `count(*)` over an inner `LIMIT 2` of at least two rows is 2. Tested over one part
of size k for the main rows of the table (r16: DISTINCT, `count(x)`, `min`, `max`, integer `sum`
without NULLs, `GROUP BY` with `count(*)`, `IN`, `NOT IN`, `ORDER BY … LIMIT`); derived for the
others.

When such a step is **not** the last hidden step, the tool has these options, in order: the
certainty test; a case split when the alternatives are few (a scalar pick has at most as many as the
inner rows); a bounded search over certificates; the certificate from the client.

### 2d. Hard shapes

| Shape | Example | Hard problem inside |
| --- | --- | --- |
| Integer `sum` or `avg` over a chosen sub-bag | `SELECT sum(x) FROM (SELECT x FROM t LIMIT 5)` | subset-sum (a dynamic program works for small numbers) |
| `sum`/`total`/`avg` with a double-class input, more than about two values | `SELECT sum(r) FROM t` with REAL `r` | none shown: no reduction is given, and no efficient check is known; search over orders |
| `group_concat` when a value contains the separator, the separator is empty, or it is an expression per row | `group_concat(x, '')` | 3-PARTITION (reasoned, not checked against the literature); practical to about 20 values |
| Lossy projection after a join that fans out, over a chosen sub-bag | `SELECT i.elem FROM (SELECT id FROM s LIMIT q) s JOIN i ON …` | exact cover |
| Join of two uncertain sources with a predicate | `(… LIMIT a) JOIN (… LIMIT b) ON θ` — also "can it be empty" | balanced biclique |

What backs each row: the dynamic program for integer `sum` is checked in r11; the order effect of a
double-class input is shown by `kbn.py`, `search2.py` to `search6.py` and the probes `p1.sql` and
`p2.sql`; the `group_concat` reduction is reasoned, and the probes `p3.sql` and `p4.sql` show the
separator effects; r06 checks that a lossy projection after a join is the projected blocks, and the
exact-cover reduction is reasoned; r07 checks that "the empty result is permitted" is a biclique
question. The reductions to subset-sum, 3-PARTITION, exact cover and balanced biclique are
reasoned, not tested. The double-class row has no reduction.

For a `sum` over a fixed input bag (no choice selects the inputs), the check is cheap in the common
cases: all inputs integer-class and no overflow in any order (the order has no effect), and the
cases in which the certainty test holds. Over a chosen sub-bag, an integer `sum` is the subset-sum
row of this table.

## What remains for a manual proof

- A claim over a symbolic database ("for every database with this schema, the result r(db) is
  permitted"). No check can run. The proof uses the same structure as the certificate: one witness
  for each step that chooses. The laws for each clause are the tool here.
- "Not permitted" for a hard shape above the search limit.
- "Permitted" for a hard shape is NOT in this list: the client gives the certificate.

## Corrections for ADR 0035 found on the way

1. **Bare columns.** The model refuses a result column of an aggregate query that is not a grouping
   term, a constant or an aggregate. ADR 0035 D2 describes picks for bare columns that the subset
   does not have. The group-row choice exists only for grouping columns with equal-but-different
   values. Checked against the code: `resolveQueryBodyTraced` in
   `Queries/Select/QueryBodyTraced.lean` refuses such a column with `.bareColumn`.
2. **"REAL sum" is too narrow.** A `sum` can read the order whenever one input is double-class.
   By `Value.sumInput?` in `Queries/Evaluation/Summation.lean`, an input is double-class when it is
   a REAL, a BLOB, or a TEXT that does not convert to an integer, for example `'0.5'` or `'abc'`.
   Two values are enough when one is an integer with |v| ≥ 2^52. Shown by `search2.py` to
   `search4.py` and, on SQLite 3.51.0, by `p1.sql` and `p2.sql`. `search5.py` found no pair of two
   doubles and no pair of an integer below 2^52 and a double that does it; `search6.py` found no
   list of two or three such integers and a double (a search that finds nothing does not show that
   none exists).
3. **Integer overflow has an exact linear test over a fixed input bag.** The failure depends on the
   order if and only if all inputs are integer-class, the total is in range, and the sum of the
   positive values is above the maximum or the sum of the negative values is below the minimum. So
   an exact test can replace a conservative one for a `sum` whose inputs no choice selects.
   Reasoned, not tested by a script: the positive values first overflow
   when their sum is above the maximum; if the total is in range, adding a negative value while the
   running sum is not negative and a positive value while it is negative never leaves the range; one
   double-class input clears the overflow or prevents it. `p1.sql` shows one case (`i1`, `i2`).
4. **`min`/`max` representative depends on the plan.** With an index, `SELECT max(x)` returns
   another tied member than without one. The wide meaning permits both; the sample gives one. Shown
   by `p3.sql` on SQLite 3.51.0.
5. **`group_concat(x, sep)`** chooses pairs (value, separator), and the first row's separator is
   dropped (`concatRows` in `Queries/Evaluation/QueryEval.lean`; `p3.sql`).
6. **The present certainty flags compare sample values only**, so `docs/semantic-subset.md` claims
   more than the code does for an aggregate under a window. Reasoned from the code: `certainCut` and
   the `SubqueryRun` flags compare the values that the sample order computed.
7. `INTERSECT` and `EXCEPT` keep the left member of a class in the model. Whether SQLite can return
   the right member is not verified.

## Not analyzed or not tested

- One CTE used twice (ADR 0035 already records independent choices as a known limit).
- Writes that read a query (`INSERT … SELECT` has its own mechanism with access orders).
- More than one level of nested `LIMIT`.
- Size and proof cost in Lean of each tool. The flow check needs no verified algorithm if a tactic
  searches and the kernel checks the certificate; this is a design idea, not tested.
- How frequent each shape is in real client queries.

## Scripts

The scripts are in [`experiments/membership-check/`](../../experiments/membership-check/README.md).
`rules/rNN_*.py` checks rule NN of the tables above by brute force; the Script column of tables 2a,
2b and 2c names the file without its suffix (`r01_02` is `rules/r01_02_windows.py`). `functions/`
has the `sum` port with its searches and the SQL probes. The README gives the run times.
