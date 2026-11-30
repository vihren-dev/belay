# Membership check for permitted results: composability across clauses and functions

Created 2026-11-30. Audience: the team. Status: analysis.
It was input for the revision of [ADR 0035](../adr/adr-0035-composable-bag-results.md) of
2026-11-30, which adopted the certificate evaluator and the membership check. The section
[Corrections for ADR 0035](#corrections-for-adr-0035-found-on-the-way) refers to the ADR text
before that revision; it is historical.
A later revision of the ADR (2026-11-30, D7) uses the rules of Tool 2 only in *finders*:
functions without laws that propose a certificate, which the check of Tool 1 then accepts or
rejects. So an error in a rule of 2a to 2c can make a finder miss a certificate; it cannot make a
result permitted that is not.

This record answers one question for ADR 0035 (PR #497): if the model does not list the
permitted results of a query, how well can it **check** that one given result is permitted, and
does the check compose across the clauses and functions of the modeled subset?

It is an analysis, not an implementation. The rules were tested by brute force on small random
cases with the scripts in
[`experiments/membership-check/`](../../experiments/membership-check/README.md); the section
[Scripts](#scripts) gives the script for each tested row. These are local results, not evidence
under ADR 0011. Statements that were only reasoned are marked "not tested" or "reasoned".

## Result in short

1. **A check with a certificate composes across the clauses and functions of Tool 1.** A certificate
   is the list of the choices that were made. Given the choices, evaluation is deterministic, so the
   check is one evaluation and one comparison.
2. **An automatic check (no certificate from the client) composes across most clauses, not all.** A
   compact description of the permitted set exists that stays exact through WHERE, projection,
   scalar functions, `UNION ALL` (a size constraint of each operand stays over the parts of that
   operand), a join with a certain source, `LIMIT`, and scalar subqueries (2b). Membership is a
   flow problem, which is polynomial, for the plain family with scoped constraints (r03_05) and
   for a join with a certain source when the result keeps all columns of the chosen row (r06).
   A join and a correlated scalar pick (rule 13c) give block parts; for block parts in general
   this record has no polynomial check, and after a join, a projection that drops the columns of
   the chosen row makes membership an exact-cover question (2d).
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
| P6 | group row | a row of the group for each reader (result column, `HAVING` condition, `ORDER BY` term); it changes a result only through a grouping term whose values compare equal but differ |
| P7 | scalar subquery without a full order | one member of the first tie group of a permitted inner result (any row of it without ORDER BY); NULL when the inner result is empty |
| P8 | final row order | an arrangement inside each tie group (always visible) |

`Expr.eval` is a function of the evaluation context and the row, so a scalar function or
operator adds no choice. The context holds the clock and the connection counters of the
statement.

## Tool 1: check with a certificate

The client, or a search, names the choices. The tool evaluates the query with these choices and
compares.

| Choice | Certificate | Change to the present evaluator |
| --- | --- | --- |
| P1, P8 | an arrangement of the records inside each tie group | local: rearrange the list before the stable sort |
| P2, P3 | the kept member of each class | local: rearrange the operand list |
| P4, P5 | an arrangement of each group, per call | local, but one list feeds several readers today; independent choices need separate parameters |
| P6 | a row for each reader of the group row; none for the one empty group of an aggregate query without `GROUP BY`, whose row is `group.headD []` | a real change in `records` (one composite row for each reader) |
| P7 and every inner result (derived source, CTE, view, compound term, `IN`, `EXISTS`) | a permitted inner result for each subquery and distinct outer context, and for a scalar subquery the chosen first row; outer rows with equal values share it (ADR 0035 D5). The outer context is the list of cells that `Query.sourceAfter` makes: the first `Query.outer` cells of the outer row, filled with NULL | small: the seam exists (`EvalContext.subqueries`), and the evaluator builds it from the certificate |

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

The outermost block's choices (P8, the outermost P1, P2, P3) are visible for the rows and
classes that the result shows. A class of P2 or P3, or a group, that a later `OFFSET`, `LIMIT`
or `HAVING` of the same block removes has a choice that the result does not show: it is hidden,
and the check completes it as 2b to 2c describe, or searches it. The check of the visible part is
a bag comparison and a size test. P4 is visible when the aggregate value can be decoded and the
result shows the group:

| Aggregate | Arrangement can be read from the value | Tested | Script |
| --- | --- | --- | --- |
| `json_group_array`, `json_group_object` | for a value that is not NULL: split the text at the commas outside strings and brackets, compare the items with the rendered inputs as bags, and compare the text with the text of the replayed order. The rendered input is `Json.sqlValueText value json`: NULL as `null`, an INTEGER in decimal, a REAL by `jsonDoubleText`, a TEXT with the JSON subtype (`Expr.givesJson`) as it is and other TEXT as a JSON string, a BLOB that `Json.readBlob` reads as a tree as the text of that tree. Each other BLOB (not JSONB, or JSONB that the model does not describe, for example `X'C70161'`) makes the value NULL (`Json.groupArray`, `Json.groupObject`); this case has no decoding. Different inputs can render as the same bytes (the INTEGER 1 and the JSON text `1`; two labels that are equal up to the first NUL byte), so the text can fix the arrangement only up to such inputs. For `json_group_object` a member is the label (`valueText`, cut at its first NUL byte, as a JSON string), `:` and the rendered value; a row with a NULL label adds no member (`Json.groupMembers`), so its position is not constrained; duplicate members are kept. A group without rows gives `[]`; an object without members gives `{}`. Parsing and comparing values is not enough: it accepts `[ 1 ]`, which the aggregate never gives. | yes, with a stand-in renderer over JSON values, TEXT and NULL (r18, r18_nulls_subtype); INTEGER, REAL, BLOB and the NUL cut are not tested | r18, r18_nulls_subtype |
| `jsonb_group_array`, `jsonb_group_object` | not analyzed | no | none |
| `group_concat`, `string_agg` | sufficient: the separator is constant, not NULL, and one byte (`concatSeparator` gives `[b]`) that no `concatText` of an operand contains; texts and separators are byte strings, also of a BLOB or of text that is not UTF-8, and the pieces are compared as byte slices. `concatRows` skips a NULL operand (no text and no separator); `concatText` gives the decimal digits of an INTEGER, `realText` of a REAL, and the bytes of a TEXT or BLOB. `groupConcatValue` is NULL exactly when every operand is NULL, the empty group included. So a NULL value is permitted exactly then; a text value is permitted when its pieces at the separator are, as a bag, the `concatText` of the operands that are not NULL. "Constant, not empty and in no value" is not sufficient: `a`, `b` with `aa` gives `aaab`, whose first `aa` starts in a value. If not decodable: hard (see 2d) | yes, over TEXT and NULL operands; INTEGER, REAL and BLOB operands not tested | r18, r18_nulls_subtype |
| `sum`, `total`, `avg` with a double-class input | no | | |

An arrangement of P4 gives one text when the rows that emit something emit equal items: for a
JSON aggregate the member or array item as above (a row with a NULL label emits none); for
`group_concat` the pair of `concatText` of the operand and `concatSeparator` of the separator
(a row with a NULL operand emits none). Reasoned from the functions above, not tested.

### 2b. Hidden choices: a compact description of the permitted set

The description is a list of **parts**. A part is a bag of rows with a size interval: "any sub-bag
of these rows with between lo and hi rows". A certain bag is a part with lo = hi = its size. A pick
of one row is a part with lo = hi = 1. For parts of rows, membership of a candidate bag is a flow
problem (polynomial); when the parts share no rows it is linear.

The *plain family* is parts of rows with two small extensions: a count of hidden rows for each
part, and one constraint on the total size. `rules/common.py` defines it. `UNION ALL` of two
descriptions that each have a total-size constraint needs one constraint for each operand, over
the parts of that operand (two disjoint scopes); membership stays a flow (r03_05).

*Block parts* are a separate extension, not in the plain family: parts whose members are small
bags of rows ("blocks"), from a join (r06) or a correlated scalar pick (r13_14, rule 13c). A
flow over rows can split a block, so it does not decide membership for block parts.

| Clause applied to a described set | Result | Tested | Script |
| --- | --- | --- | --- |
| `LIMIT`/`OFFSET` without ORDER BY on a certain bag | exact, one part | yes | r01_02 (rule 1) |
| `ORDER BY … LIMIT … OFFSET` on a certain bag | exact, at most two cut parts | yes | r01_02 (rule 2) |
| WHERE | exact (with hidden rows) | yes | r03_05 (rule 3), r03_global_cex |
| Projection, scalar functions | exact; membership by flow | yes | r03_05 (rule 4) |
| `UNION ALL` | exact: the parts of both operands; a size constraint of each operand stays over the parts of that operand | yes | r03_05 (rules 5, 5b) |
| Join with a certain source (inner, left) | exact with blocks, a hidden row as an empty block; membership polynomial while all columns of the chosen row stay; after a projection that drops them, an exact-cover question (2d) | yes | r06 |
| `LIMIT` without ORDER BY over a described set | exact as a union of two descriptions; each further nested `LIMIT` can double the count | yes, one level | r08 |
| `DISTINCT` over a certain bag (P2) | exact: one part for each class; NULL is one class (reasoned) | yes, values without NULL | r09_10 (rule 9) |
| Scalar subquery, not correlated (P7), over a certain inner result | exact as one alternative for each value that can come first: any inner row without ORDER BY, a row of the first tie group with ORDER BY, NULL for an empty inner result | yes | r13_14 (rule 13a) |
| Scalar subquery, correlated, in a result column or in WHERE | exact as block parts: one block part for each distinct outer context; the outer rows with equal values share the pick. Membership is not analyzed | yes, the description | r13_14 (rule 13c) |
| `min`/`max` representative (P5) | one pick for each call and group from the values that compare equal to the extremum. `extremum` skips NULL, so a group whose values are all NULL gives NULL and this pick has no choice | not tested; same shape as `DISTINCT` over a certain bag | none |
| group row (P6) | one pick of a row of the group for each reader, also when an aggregate of the group is NULL | not tested; same shape as `DISTINCT` over a certain bag | none |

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
| `count(*)`, `count(x)` | block parts (2b) | no formula: the interval rule fails (a choice between a block of one row and a block of three rows gives 1 and 3, not 2). Membership is not analyzed | the counterexample only | r11 |
| `min`, `max` | one part of size k | counting test for each candidate | yes | r11 |
| `GROUP BY g` with `count(*)` | one part of size k | counts c_g with 1 ≤ c_g ≤ size of the group and Σ c_g = k. Keys without NULL. Only when the result shows the one grouping key of each group; without the keys the counts must be matched to the groups (not analyzed) | yes | r11 |
| `DISTINCT`, `GROUP BY` keys | one part of size k; several parts with hidden rows | one part: a set K of classes and, for each class in K, the row of the result that is a member of T in that class, with \|K\| ≤ k ≤ the rows of T in K. Several parts: no pooled inequality (each part has its own bounds); `member_distinct_multi`, a flow that enforces the bounds of each part and one row of each class of the result. Values without NULL | yes | r09_10 (rule 10) |
| `x IN (…)`, `NOT IN` (with NULLs) | one part of size k | Only when the comparison of the operand with the inner values is an equivalence on these values (one affinity and collation for all of them; `comparisonOperands` with TEXT affinity on one side only can break this). From `inValue`: an empty inner result gives 0 (`NOT IN`: 1) also for a NULL operand; otherwise a NULL operand gives NULL, a match gives 1 (`NOT IN`: 0), else a NULL in the inner result gives NULL, else 0 (`NOT IN`: 1). `WHERE` keeps a row only for 1. `IN`: the outer rows that are not NULL whose class is in a set S of matched classes, with \|S\| ≤ k ≤ the rows of T in S plus the rows of T outside the classes of the outer rows (NULL included). `NOT IN`: for k = 0 every outer row. For k > 0: when T has a NULL, the empty result (with a chosen NULL no row gets 1); and, when k ≤ the rows of T that are not NULL, the outer rows that are not NULL whose class is not in S, for each such S over those rows | yes | r12 |
| `EXISTS` | plain family with hidden rows, without a global constraint | from the smallest and largest size | yes | r13_14 (rule 14) |
| `ORDER BY … LIMIT` | one part of size k; several parts with hidden rows (flow) | counting test on the keys of the rows left out | yes | r15 |
| `INTERSECT`, `EXCEPT` | one part of size k on one side, or on each side | counting test; dynamic program when both sides are uncertain | yes | r17 |
| decodable aggregates (2a) | one part of size k | decode the bag D of emitted items; a row that emits no item (2a) is still a chosen row. Permitted exactly when D is a sub-bag of the items that the rows of T emit and \|D\| ≤ k ≤ \|D\| + the rows of T that emit no item (reasoned). Independent picks and block parts: not analyzed | not tested | none |

For the steps that r16 tests (below) there is also a cheap exact test for "the output is the
same for every choice"; for the other steps of the table such a test is not analyzed. When it
holds, the value is certain again and the composition continues as if no choice was
made. Example: `count(*)` over an inner `LIMIT 2` of at least two rows is 2. Tested over one part
of size k (r16: DISTINCT, `count(x)`, `min`, `max`, integer `sum` without NULLs, `GROUP BY`
with `count(*)`, `IN`, `NOT IN`, `ORDER BY … LIMIT`). r16 includes NULL for `count(x)`, `min`,
`max`, `IN`, `NOT IN` and `ORDER BY … LIMIT`; it tests `DISTINCT`, `sum` and the `GROUP BY` keys
without NULL, so their tests with NULL inputs are not analyzed. A test for an aggregate over a part
that can be empty must include the value over no rows. From `Aggregate.eval`: `count(*)` and
`count(x)` give 0; `sum`, `avg`, `min`, `max` and `group_concat` give NULL; `total` gives 0.0;
`json_group_array` gives `[]` and `json_group_object` `{}`.

The formulas of 2c decide the output of the step. When a later `HAVING`, `OFFSET` or `LIMIT`
removes groups or classes from the output, the choices for the removed ones are hidden: the check
completes them with a certainty test or a search, or gives no answer.

When such a step is **not** the last hidden step, the tool has these options, in order: the
certainty test; a case split when the alternatives are few (a scalar pick has at most as many as the
inner rows); a bounded search over certificates; the certificate from the client.

### 2d. Hard shapes

| Shape | Example | Hard problem inside |
| --- | --- | --- |
| Integer `sum` or `avg` over a chosen sub-bag | `SELECT sum(x) FROM (SELECT x FROM t LIMIT 5)` | subset-sum (a dynamic program works for small numbers) |
| `sum`/`total`/`avg` with a double-class input, more than about two values | `SELECT sum(r) FROM t` with REAL `r` | none shown: no reduction is given, and no efficient check is known; search over orders |
| `group_concat` when a value contains the separator, the separator is empty or NULL, or it is an expression per row | `group_concat(x, '')` | 3-PARTITION (reasoned, not checked against the literature); practical to about 20 values |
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
cases in which the certainty test holds. For `total` and `avg` over integer-class inputs, an order
that overflows starts the approximate sum; `search7.py` found no list of two to four integers on
which this changes the value, which does not show that none exists. Over a chosen sub-bag, an
integer `sum` is the subset-sum row of this table.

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
   order if and only if all inputs are integer-class (NULL is not an input: `Value.sumInput?`
   skips it), the total is in range, and the sum of the
   positive values is above the maximum or the sum of the negative values is below the minimum. So
   an exact test can replace a conservative one for a `sum` whose inputs no choice selects. It
   applies only where the query evaluates the aggregate: with `LIMIT 0`, `Query.fails` is false
   and no group fails. Every other group counts, also one that `HAVING`, `OFFSET` or `LIMIT`
   removes, because `Query.fails` reads all groups after `WHERE`.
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
- Membership over block parts (a join, rule 13c), also for `count` and the decodable aggregates.
- `jsonb_group_array` and `jsonb_group_object`; a BLOB input of a text JSON aggregate (valid
  JSONB renders as JSON text; another BLOB makes the value NULL).
- A proof that `total` and `avg` over integer-class inputs do not read the order when an order
  overflows. `search7.py`, `search8.py` and, for five lists of 4.7 to 8.4 million integers in
  three orders, `search9.py` found no case. Reasoned, not proved: each
  Kahan-Babuska-Neumaier step keeps the exact rounding error while the error term stays below
  2^53, which holds for at most about 2^21 inputs, so each order gives the double nearest to the
  exact sum. The model cannot prove this today: Lean's `Float` operations are opaque, and the
  model has no law about them.
- NULL keys for `GROUP BY` with `count(*)` in 2c, and the certainty tests of r16 for
  `DISTINCT`, `sum` and the `GROUP BY` keys with NULL inputs. (The membership formula for integer
  `sum` over one part of size k is tested with NULL inputs in r11.)

## Scripts

The scripts are in [`experiments/membership-check/`](../../experiments/membership-check/README.md).
`rules/rNN_*.py` checks rule NN of the tables above by brute force; the Script column of tables 2a,
2b and 2c names the file without its suffix (`r01_02` is `rules/r01_02_windows.py`). `functions/`
has the `sum` port with its searches and the SQL probes. The README gives the run times.
