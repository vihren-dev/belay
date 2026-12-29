# Observation · Sufficient information and executable readers

Import [`BelayRelational.Observation`](../BelayRelational/Observation.lean) for definitions
and [`BelayRelational.Observation.Laws`](../BelayRelational/Observation/Laws.lean) for proofs.

## What must a client supply?

An observation is an ordinary function from a state S to an answer.
For a summary a and target b, the central equation is

```lean
structure Rule (a : S → A) (b : S → B) where
  decode : A → B
  sound : ∀ s, decode (a s) = b s
```

A client may run the reference b directly. To use the rule, supply
a source for a and call the decoder on its result. The target occurs
in the proof. A decoder can capture other data, so its cost and the
cost of producing the summary require separate evaluation.

Foundations `Summary.Enough a b` says equal summaries imply equal answers.
Every rule implies this condition. By `Summary.factor` and `image_iff`
the converse gives existence of a rule on `Summary.encode a`. This is a
mathematical existence claim. Execution requires an actual decoder.
No classical representative selection is needed in the executable API.

Two restrictions matter.

* **Reachable states.** Use a subtype of valid inputs, or `along` to
  precompose both observations with a producer. A law established on
  sorted feeds cannot be applied to arbitrary lists without evidence.
* **Reachable summaries.** A plain decoder accepts every A. Correctness
  and uniqueness are required only on the image of a. A decoder needing
  evidence of reachability can instead accept `Summary.Image a`. Build a
  rule for `Summary.encode a` directly or restrict an existing rule with
  `onImage`. For S empty, A Unit and B empty, sufficiency holds but there
  is no total function from A to B. The client checks this edge case.

## Composition

| Operation | Guarantee |
|---|---|
| `identity a` | Read a directly |
| `r.chain t` | Compose decoders from a to b to c |
| `r.along f` | Reuse the decoder on inputs produced by f |
| `r.pair t` | Decode both answers from one supplied summary |
| `r.cast h` | Retain the decoder under pointwise target equality |
| `r.onImage` | Accept the reachable subtype |
| `r.read src` | Run a Foundations program once and decode its answer |

`pair_iff` characterizes joint decodability from a common summary.
Pairing does not deduplicate work inside the decoders. `run_chain`
permits composing rules before executing a program. `Rule.coherent`
transports Foundations `Deferred.Coherent` under the same contract.
Use `Program.bind` directly for an adaptive source. The theorem
`Rule.continueWith` proves substitution for the continuation in the
original world. A client with
a pending answer can use [Demand.lower](Demand.md) as its source.

## Substitution in execution

`context_iff` gives a criterion for deterministic Foundations programs.
For all producers p and q, agreement after projecting their successful
values through see licenses substitution before continuation k exactly
when every admissible w satisfies

```lean
Summary.Enough see (fun x => run w (k x))
```

Necessity follows by choosing constant producers. Sufficiency follows by
splitting on the two runs. Earlier gaps must agree including reasons.
The criterion concerns all producers. For the same specific upstream
program, `bind_congr` requires continuation agreement only on reached
values in each admissible world. A modeled failure can be a tagged
value. Preserve the tag whenever the consumer observes it.

`transfer` carries pointwise agreement to Foundations `Outcomes` under
any admissibility predicate, including a history restriction. Equality
of isolated outcome sets does not establish agreement in a shared world.
The [Demand counterexample](Demand.md) distinguishes a bit from
its negation. These laws preserve terminal results and gaps. Clients
observing traces, costs or effects need additional laws.

## Reader checks

The client instantiates [Order.page_blocks](../BelayRelational/Order/Laws.lean) on a bounded
prefix of an accepted block followed by a rejected block. It also chains
[Keys.size](../BelayRelational/Keys/Laws.lean), [Finite](Finite.md) erasure and Order slice
size to answer page count and existence from a single multiplicity.
Equal counts cannot determine the first payload.

In a separate three-bit fixture, an eager program reads parent presence,
class membership and tie orientation. The adaptive source skips the class
when absent and always skips orientation. Across all eight worlds at
offset zero and limit one, the measured totals are 24 and 12 ask nodes.
The result proof covers all natural offsets and limits and an arbitrary
prior bounds program, including gaps. This measures question demand only.
The source is hand-written and may still read presence for a zero limit.
