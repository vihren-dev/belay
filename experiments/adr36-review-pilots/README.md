# Pilots for the review of ADR 0036

These pilots give numbers for the points of the review of ADR 0036 (pull request #540). They are
local measurements, not evidence of the Nix checks. No pilot changes the model: the one pilot
that edited model files (P4) keeps its edit as a patch in `raw/`.

Inputs:

- The compiled declaration graph of the model at `c26a6d55`, the baseline of the ADR audit
  (`tools/theorem_dependency_exporter.lean`).
- The compiled declaration graph of all four packages of the E-MOD1 tree (change `uwovltuu`).
- The audit scripts of the pull request (`experiments/model-structure-audit/`), imported by P1.

| Pilot | Question | Script | Result |
| --- | --- | --- | --- |
| P1 | How many declarations does the concept partition move away from the concept of their folder, and how large is each concept? | `p1_partition_lifts.py` | `raw/p1-partition-lifts.txt` |
| P1b | How many declarations could be in a lower concept than the audit gives them? | `p1b_partition_slack.py` | `raw/p1b-partition-slack.txt` |
| P2 | Does the `Bags` of E-MOD1 satisfy the closure rule of D4.2? | `p2_p5_reachability.py` | `raw/p2-p5-reachability.txt` |
| P3 | Can a check compare the values of definitions before and after a restructure? | `p3_declaration_values.lean`, `p3_compare.py` | `raw/p3-declaration-values.txt` |
| P4 | Does `import all` in the law files work in place of `@[expose]` on each definition file? | `probe-import-all/`, `raw/p4-hide-bodies.patch` | `raw/p4-import-all-probe.txt` |
| P5 | Which model theorems does nothing use? | `p2_p5_reachability.py` | `raw/p2-p5-reachability.txt`, `raw/p5-unreached-theorems.txt` |
| P6 | How do the model code lines divide into theorem statements, proofs and other code? | `p6_law_line_shape.py` | `raw/p6-law-line-shape.txt` |

## Results

**P1.** *(Run on the round-1 draft of `concept_strata.py` before explicit seed rules were added for
`Shared.Resolved.*` and `Schema.Dispatch.*`; see `../model-structure-audit/raw/concept-dag-audit.json`
for the updated explicit-seed diagnostics: `636` moves / `4.6%` and `96` mixed files / `7.8%`.)*
The round-1 partition moved 1,133 of 13,746 non-internal declarations (8.2%) away from the concept
of their folder: 350 up and 783 down. `Execution` received 332 of the 350 that went up. The four
largest folders that matched no rule held 1,890 declarations, which started in `Execution`. 128 of 1,236 source
files (10.4%) held declarations of more than one concept. Four concepts held 88% of the code
lines: `Execution` 19,595, `Mutation` 16,478, `Query` 13,597 and `Resolution` 9,960.

**P1b.** *(Run on the same round-1 draft; updated explicit-seed slack in
`../model-structure-audit/raw/concept-dag-audit.json` is `8,876` / `64.6%`.)* The references of 9,160
non-internal declarations (66.6%) permitted a lower concept than the round-1 audit gave. The folder map decided the concept of these declarations, not the graph. 246
declarations of `Shared.Resolved` referenced nothing above `Values` and were in `Execution` only
because their folder matched no rule. 791 declarations of `Mutation` referenced nothing above
`Catalog`.

**P2.** Of the 38 theorems in `Bags/Defs`, `Bags/Choices` and `Bags/Eval`, definitions or
instances reference 34. Four break the rule of D4.2 and must move to a law file:
`Bag.card_ofList`, `Bag.ofList_append`, `ND.ext` and the instance `ND.instLawfulMonad`
(a `LawfulMonad` instance is a theorem for the kernel).

**P3.** The script prints a type hash and a value hash for each authored declaration in 7
seconds for the 281 declarations of `Bags`. Between the baseline and the E-MOD1 tree it finds
281 declarations in both, 0 different kinds, 0 different types, 5 new theorems, and 1 of 72
values different. The different value is the instance `Ranked.decidableForallArrange`: the
source text is the same, and the value contains a proof (`by simp`) whose term changed. A
check for production must remove proof terms from values before it hashes. The first version of
the script reported 27 declarations with false differences, because Lean numbers its helper declarations
(`match_1`, `_proof_2`) by file; the script now replaces each helper with a hash of its content.

**P4.** In the probe, an edit of a body without `@[expose]` rebuilds the definition file and the
law file that has `import all`; the files of the later concept are replayed. The same edit of an
exposed body rebuilds each importer. In the E-MOD1 tree, `Bags/Choices` and `Bags/Eval` build
without `@[expose]` when the 9 law and internal files get `import all` and 3 theorems change
from `:= rfl` to `:= by rfl` (a public theorem with the term `rfl` needs exposed bodies). All
four packages then build (4,083 jobs). `Bags/Defs` must stay exposed: its definitions are types
(`ND`, `Bag`) that the signatures of other declarations unfold. Limits: all importers outside
`Bags` are plain files, and a plain file sees each body. The pilot does not show how many
bodies the later concepts need after they become `module` files. A later `module` file cannot
use `decide` or `rfl` through a hidden body.

**P5.** The model has 3,138 authored theorems outside example modules, with 42,668 code lines.
Kernel references from the other packages and the model examples reach 1,597 of them. With the
Lean test files, the documents and each theorem with an attribute as more roots, 601 theorems
with 7,186 code lines stay unreached (16.8% of the theorem lines). The match of names in test
files accepts each dotted suffix, so it can only make the count smaller. The largest groups are
`Queries.Steps` (115 theorems, 2,165 lines), `Schema.Rows` (72, 1,015) and
`Queries.Evaluation` (121, 755). The other packages reference 193 model theorems directly.

**P6.** Of 68,336 model code lines, 14,048 (20.6%) are theorem statements, 28,892 (42.3%) are
proofs and 25,396 (37.2%) are other code. The longest 10% of the proofs (312 theorems) hold
12,299 proof lines. 1,238 proofs have at most 3 lines. A change of the proof method can remove
lines only from the 28,892 proof lines.

## Pilots for the third review (ADR head `cdceec1e`, 2026-12-09)

**P7.** `Certificates` as `module` files over the hidden bodies of `Bags`
(`raw/p7-certificates-module.patch`, which includes the patch of P4). The 4 files and the facade
get `module`, `public import` and `public section`; the 2 files that prove facts about
definitions of their own concept get `import all`. One definition of `Bags/Eval` must be
exposed: `Ranked.windowLists`, which a law of `Certificates` unfolds with `simp`. All four
packages then build (4,083 jobs). This is the first measured boundary between two `module`
concepts: 1 exposed definition of the 2 hidden files.

**P3 on the whole model** (`raw/p3-whole-model.txt`). The script needs 6 seconds for the 13,308
authored declarations of the model; the output has 0.9 MB (name, kind and two hashes for each
declaration). Between the baseline `c26a6d55` and the pilot tree on a later parent (101 model
files differ): 13,303 declarations in both, 1 type and 4 values differ.

**P8.** (`raw/p8-unfold-lower-bound-and-private-names.txt`, script in the scratchpad of the
session, not kept.) At the baseline, proofs of a higher concept reference an equation lemma of
at least 37 definitions of a lower concept. This is a lower bound for the list of exposed
definitions: `rfl`, `decide` and `unfold` of a definition without recursion leave no reference.
No two private declarations of the model have the same user name (126 private source
declarations).
