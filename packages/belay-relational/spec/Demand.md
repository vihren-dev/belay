# Demand · Shared decisions in Foundations programs

Import [`BelayRelational.Demand`](../BelayRelational/Demand.lean) for definitions
and [`BelayRelational.Demand.Laws`](../BelayRelational/Demand/Laws.lean) for proofs.

For dynamic inputs, bind the upstream program before reading a decision.
Either use input-indexed answers or decode finite codes in the resulting
family. A repeated code after regrouping may name a different row. The
caller must specify which observation is shared.

## Three operations

| Operation | Meaning |
|---|---|
| `observe d f g` | Map one deferred value a to the pair (f a, g a) |
| `lower q d` | Demand the typed answer of q only when d is pending |
| `pair q d r e` | Sequence two lowerings in the same world, returning their pair |

Use Foundations `Deferred X A` for any pending object, including a section,
a legal layout, or a dependent pair of both. The client owns the interface
I, question identity q and contract. The index X for lowering must be
`I.A q`. Distinct questions can have different answer types. For a saved
program computing X directly, use Foundations `Deferred.demand` and its
coherence laws. Existing embeddings can supply typed question identities.

A fixed world w gives one answer to each question. Program execution is
deterministic in w. For example, with q a Boolean orientation question,

```lean
lower q (observe (Order.rankTwo ranking x y) id Bool.not)
```

returns the two positions of one ranking. A strict comparison constructs
a return. A tie constructs one request whose answer b gives (b, !b).
An additional policy may constrain which orientations are reachable.
Demand never allocates a question, samples alternatives or infers whether
different invocations should share an answer.

## Demand and sharing

`lower_known` and `lower_pending` specify the program constructors exactly.
The former asks zero questions, the latter asks once even if the pending
function is constant. Use `Deferred.certify` with an invariance proof to
make a constant known, or `Deferred.collapse` for a finite Boolean case.
These are explicit transformations. A pure map alone can retain a pending
request. The counts concern program requests, excluding construction cost.

`lower_run` returns the value of d at w q. `pair_run` evaluates d at w q
and e at w r. If q and r coincide, repeated requests agree. `fuse`
proves the same result in every world when replacing both calls by one
lowering of `Deferred.lift₂ Prod.mk d e`. This can change the read trace.
For two projections of the same value, prefer `observe` before lowering.
For adaptive control flow retain Foundations `Program.bind` and construct
only the demanded branch.

## Exact possibilities

Use Foundations `Exec.Outcomes` with an admissibility predicate ok, usually
`c.valid` or `fun w => c.valid w ∧ Agrees prior w`. A reachable answer x
has a witness `Sat ok [⟨q,x⟩]`. Joint answers require a single witness.
The central theorem `pair_outcomes` is

```lean
Outcomes ok (pair q d r e) o ↔
  ∃ x y, Sat ok [⟨r,y⟩,⟨q,x⟩] ∧ o = .value (d.eval x, e.eval y)
```

This history specifies assignments, including any unused answer in a
complete world. It does not record physical requests. Even a known result
has no possible outcome under an inconsistent prior. Use `Contract.hasWorld`
for a valid base contract and prove satisfiability separately after evidence.

To replace Sat by a simpler policy P, `pair_policy` requires both directions.
Every admissible world obeys P, and every pair satisfying P extends to a
whole admissible world. The first direction alone gives an upper bound.
Independent marginal witnesses do not establish joint realizability.

For two tied regions the same program admits four orientation pairs with
unconstrained answers and two under synchronization. Recording the first
answer under synchronization fixes the second. These are explicit example
contracts, with no claim that a particular database uses either policy.

## Safe replacement

`lower_congr` characterizes equal results in every admissible world by
equality of evaluations at every reachable answer to the same question.
This permits replacement in a result-consuming context that also reads
that question. The client proves that returning a free bit and returning
its negation have identical isolated outcomes. Pairing each with the
original bit separates them. A context observing costs, traces or external
effects requires its own preservation proof.

To observe [representatives](Keys.md), the client
uses a section s and a layout of exactly `Keys.representatives s`.
For a fixed family the count of a page with offset d and limit n is
`min (d+n) (Keys.labels k r.rows).ids.length - d`. This follows from
Finite tabulation, layout legality and the Order slice law. Certification
makes the count program return directly even when selection and layout
are correlated. Uncertainty about membership can still change this count.
