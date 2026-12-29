# Finite · Finite families and occurrence identity

Import [`BelayRelational.Finite`](../BelayRelational/Finite.lean) for definitions
and [`BelayRelational.Finite.Laws`](../BelayRelational/Finite/Laws.lean) for proofs.

## Contract

A finite family of A over keys I is a finite partial function from I to A
with an enumeration of its domain. Each active key denotes exactly one
occurrence. Several keys can denote equal values. The empty family exists
for every I and A, including I = Nat and A = Empty. Keys are local to
their source. Ordering semantics, permitted choices and external identity
are supplied by clients.

Use Foundations `Occurrence I A` for one key and payload, and
`Weighted.Domain I` for active IDs and uniqueness. Here domain membership
means presence even when a value has weight zero in some later observation.
No zero-weight convention, equality, order, hashability or default value
is imposed on A. This is a fixed-world collection. Foundations
`Indexed.Family X A` describes possible values at an index, a separate role.

The public construction `Family.mk os h` accepts a list of occurrences
and a proof that its projected keys have no duplicates. Export
`occurrences` and `unique` and the extensionality law below. Storage can
be optimized separately using a refinement theorem. No client should need
a value at an inactive key.
The reference list has linear lookup. A client with a known domain and
function can tabulate without ever comparing keys.

## Constructors and observations

Here `r : Family I A`. The second family `s` can have different IDs or
payloads where the operation permits it. Methods omit the receiver `r`.
All type parameters are Lean `Type`, matching Foundations.

| Public name | Input → output | Guarantee |
|---|---|---|
| empty | Family I A | No occurrences |
| single | I → A → Family I A | Exactly the supplied pair |
| tabulate | (d : Weighted.Domain I) → (∀ i, i ∈ d.ids → A) → Family I A | Enumerate d.ids in order with the associated values |
| ofList | List A → Family Nat A | Assign zero-based positions once |
| occurrences | List (Occurrence I A) | Identity-bearing enumeration |
| domain | Weighted.Domain I | Keys in the same enumeration |
| rows | List A | Erase only keys |
| lookup? | [DecidableEq I] → I → Option A | Outer none means absent, some none can be a present value |
| SameBag | Family J A → Prop | List.Perm of payload enumerations, even across different ID types |

There is no implicit conversion between lists and families. Assign positions
before filtering, selecting representatives or permuting if those identities
will be needed later. Reapplying ofList after erasure can assign new keys.
Use tabulate with Fin or another explicit domain for bounded indices.
Nat positions let one bind handle different child lengths directly.

### Choosing the observation

| Claim | What it preserves |
|---|---|
| r = s | Identical ordered occurrences, including keys |
| r.occurrences.Perm s.occurrences | Identity and payload up to reordering |
| r.rows = s.rows | Payload sequence with duplicates |
| r.SameBag s | Payload multiplicity, ignoring order |
| ListModel.support r.rows = ListModel.support s.rows | Presence alone |

The second and third claims are incomparable. Swapping distinct rows
preserves the former. Renumbering unchanged rows preserves the latter.
Use Foundations ListModel.sequence, support and bag directly. Permutation
needs no equality instance. Converting to numeric counts requires decidable
equality on the counted values. No coercion to a global set or bag.

## Operations

| Name | Argument → result | Occurrence behavior |
|---|---|---|
| project | (A → B) → Family I B | Preserve keys even if values collide |
| restrict | (Occurrence I A → Bool) → Family I A | Stable subsequence, original keys |
| select | (A → Bool) → Family I A | Payload-only restriction |
| unionAll | Family J A → Family (Sum I J) A | Left then right, tagging both sources |
| extend | {K : I → Type} → (∀ i, A → Family (K i) B) → Family (Sigma K) B | Enumerate parents then their children, key each child by its path |
| bind | (A → Family J B) → Family (Σ _ : I, J) B | Payload-only expansion with uniform local key type |
| product | Family J B → Family (Σ _ : I, J) (A × B) | Derived nested pairs, left-major |

In extend the callback receives the actual key and payload together. It
runs only on active occurrences. The child key type depends on the parent
key. For a dependent child type indexed by payload,
use a key-indexed family of types when possible or explicitly enumerate
children with local positions. The latter preserves multiplicity but
changes child IDs. The uniform bind is deliberately narrower. The concrete
path type is a dependent pair even when the child ID type is constant.
There is no Monad instance on Family I since bind changes its key type.

A pure inner join is a bind whose child is a selection followed by projection.
A client may run the corresponding flatMap directly. Do not require product
materialization. Use an explicit policy above Finite for unmatched padding,
effectful predicates, nullable comparisons, grouping or order selection.

## Public proof interface

The exact statements are [checked in Lean](../BelayRelational/Finite/Laws.lean). The public laws are grouped below.

* Construction and lookup via ext, rows_empty, rows_single, rows_ofList,
  ids_ofList, domain_tabulate, mem_tabulate, lookup_none and lookup_some.
* Identity via ids_project, project_project, mem_restrict, select_project,
  ids_unionAll and mem_extend. A child path exists exactly when its parent
  and that parent's particular child exist.
* Execution via rows_project, rows_select, rows_unionAll, rows_extend,
  rows_bind and rows_product. Prefer simp orientation from row observations
  to List operations. Keep rows_extend explicit when parent keys matter.
* Composition via bind_assoc and bind_congr. Association is an equality
  after row erasure. Nested keys require explicit reassociation. Bag
  congruence applies to payload-only continuations.
* Observations via sameBag_iff, bind_bag, bind_support, bind_length,
  bind_any and bind_first.
  Count sums the child counts. Membership needs a parent and a child.
  First follows this enumeration and can stop at the first nonempty child.
  None of these pure equations licenses dropping visible effects.

For other list facts rewrite rows and reuse Std or Foundations, including
ListModel.project_bag, project_support and append_bag. Avoid duplicating
them with a parallel relational theorem vocabulary.

## Client checks

Exercise nullable absence, empty types, duplicate projections, tagged
self-union, local child IDs, empty groups, varying key types, identity loss
on rekeying and an arbitrary-input join law. The list implementation makes
no constant-time random access or fused execution guarantee. Ordinary list
operations remain available without constructing a family.
