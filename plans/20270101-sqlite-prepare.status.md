# P2 · SQLite frontend and preparation · 2027-01-01

[Task](20270101-sqlite-prepare.task.md) · [P1](20270101-sqlite-domain.status.md) ·
[Public interface](../packages/belay-sqlite/README.md)

P2 implements the preparation contract of the SQLite production specification
v1 on P1 at `643efa63`. DONE for P2. Execution belongs to P3.

## Preparation and translation

* The text package reads and writes syntax through
  `BelaySqliteDomain.Codec.Syntax`. The reference model owns the evaluator
  error codec. The text translator no longer builds the reference evaluator.
* `BelaySqlite.Exec` prepares syntax against the shared domain.
  `BelaySqlite.Laws` proves erasure to the traced resolver, preservation of
  errors and equality of fresh and reused requests under the same callback.
  The resolver's predicted catalog never updates a connection.
* The low-level `Traced` constructor gains a visit log. The public
  `resolveStatementTraced` result keeps its original type. Successful operand,
  insertion and ordinary query block visits record what resolution used,
  including hidden aggregate slots. The log describes resolution work,
  including completed steps before a refusal. It does not record execution.
* `Request.check` checks the whole resolution state, profile and mode.
  A stale handle triggers preparation before binding. The checked interface
  rejects extra values. The reference evaluator continues to ignore them.
  The execution callback must check live support on every call. P3 owns
  runtime support and publication of the actual successor state.

## Verification

The installed consumer checks a syntax round trip, unary plus on a bound
parameter, a changed double-quote setting at LIMIT zero, surplus values
and failure precedence. The compiled dependency check examines the
reference and preparation imports separately. The first run exposed eight
proofs used only to order result rows. The reference row order now imports
these from `Values.Core.RowOrder`. Preparation uses the comparisons alone.

The Nix comparison against P1 covers 64 frozen restriction cases, 128
translations and 141 reached statements. Two schema checks reject before
resolution. Two more reject in schema resolution and 60 reject in the
script. The comparison checks the phase, restriction, reason, position, path and recorded
name occurrences. This comparison checks the frozen cases. The erasure law
compares P2 to the shared resolver for arbitrary statements.

## Independent review

Both AGY reviews of the full diff from P1 to `6747289f` exited with code 3.
Neither supplied a usable report. The records are
`20270101T212242Z-6747289f` and `20270101T212322Z-6747289f`. There is no
automated review verdict for this change.

## Reuse

In separate Lean environments built by Nix, all 887 implementation and
610 proof declarations in the S0 resolution inventory keep their P1 types.
858 implementation bodies and 561 proof bodies match as kernel terms.
An unchanged body may call a changed dependency. These figures measure
direct reuse. They do not measure semantic equivalence to P1. The axiom
check for the new package and its imported domain covers 9,894 kernel
theorems including generated proofs. It finds only `Quot.sound`,
`Classical.choice` and `propext`.

## Checks for change `puoqzpxtuzuo`

The focused Nix checks cover packages, model examples, documentation,
theorem dependencies, unreached model laws and the public documentation
inventory. The locked verdict covers 62 corpora. The package check
includes the standalone Lean consumer. After review, the domain's explicit
Lake module list gained the row order module that the import graph already
included. No Lean definition changed in that correction. The PR records
the final verification of the package list and broader build checks.

## Operand reduction

The first full run on `7fa77e32` exposed a regression in Lean reduction.
Checking a tied scalar row exceeded the default heartbeat limit. The
table-rebuild proofs also exhausted memory. GitHub reproduced the
scalar failure. The operand resolver wrapped the recursive match in
`Traced.retain`. Even a client projecting only the resolution result
could pay for reducing this expression.

The resolver now matches on the syntax first. Each branch calls the same
local `finish` function to record the visit. The projection lemma and
`resolveOperandTraced_last` check the result and final visit, including
the nested pattern for negated numeric literals. No test statement,
timeout, heartbeat limit or production capability changed.

For change `pzlntlmn`, the Nix package, model example, documentation,
proof dependency and unreached-law checks passed. The 64 restriction
answers, paths and traces and the S0 comparison rows match the first
run. The standalone audit now includes the private projection lemma.
The full suite includes the original expression completeness, table
rebuild and session preservation examples.

## Parameter affinity

Change `qowkyxup` retires the optional `parameter_affinity` text substitution.
The branch now records a visit, so the old source fragment no longer
matches. The theorem `resolveOperand_arm_parameter` still proves the
absence of affinity for every parameter number. The authored
`parameter-no-affinity` case still compares integer, text and real
bindings with literals. The source checks include the guard inventory.
