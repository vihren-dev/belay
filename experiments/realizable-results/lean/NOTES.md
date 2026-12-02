# Realizability in Lean: notes

Compile: `./build.sh` (oleans go to `/tmp/claude-1002/adr34-scratch/realizable-lean/olean`,
or to the directory given as the first argument). It needs the built model package; it does
not rebuild it. `Axioms.lean` prints the axioms of the main theorems: only `propext`,
`Classical.choice` and `Quot.sound`.

## What is proved

The shape of each main law is an equality of `ND (List α)`: the lists that the meaning
permits are the image of a list evaluator over the arrangements of the table bag.

- `Realizable/Block.lean`: one block (WHERE, ORDER BY with a total preorder, OFFSET, LIMIT).
  `observed_meaningBlock`: `meaningBlock … (ofList l) >>= arrange = evalBlock … <$> (ofList l).arrange`.
  A1 = `block_realizable`, S1 = `block_sample`. A block without ORDER BY is `le := fun _ _ => true`.
- Order-dependent aggregate over a block: `observed_aggregate`, `aggregate_realizable_iff`.
  This is the reading in which the aggregate reads the ranked rows of the block in a permitted
  order, so the tie groups of the block are kept. It follows from the block law by the monad
  laws only (`observed_map_of_observed`).
- `Realizable/Nested.lean`: inner block without ORDER BY, read as a bag (`Ranked.toBag`),
  then an outer block with any filter, total preorder, OFFSET and LIMIT. Fully general (any
  `skip1`, `keep1`): `observed_meaningNested`, `nested_realizable_iff`. One stored order serves
  both blocks.
- `Realizable/Counterexample.lean`: inner ORDER BY `x` that the outer block forgets. On rows
  `1, 2` the meaning permits `[2, 1]`; the composed evaluator gives `[1, 2]` on every stored
  order (`forgetful_not_realizable`).

## What made item 3 easy

The general composition law `observed_bind_toBag` needs one extra fact: the outputs of the
inner step over all stored orders are closed under permutation. For a block without ORDER BY
this holds (`evalBlock_trivial_perm_closed`): permute the filtered rows so that the slice is any
permutation of itself, then permute the table so that its filter is that list. An inner block
with ORDER BY can lose this closure, because its outputs are sorted lists: the two-row
counterexample (`SELECT x FROM (SELECT x FROM t ORDER BY x)` over `1, 2`) shows it, and the
law is false there. It does not always lose it: with `LIMIT 1` each output has at most one row,
so the outputs are trivially closed. So closure under permutation is exactly where
realizability of a `toBag` composition lives.

## Lemmas that belong in the bag module

All in `Realizable/Lists.lean`, stated for any element type and order:
`insertStable_of_forall_le`, `stableSort_of_pairwise` (the stable sort of a sorted list is the
list; needs no totality or transitivity), `stableSort_trivial`, `exists_perm_filter_eq`,
`exists_perm_take_eq`, `exists_perm_drop_eq`, `exists_perm_slice_eq`. Also the generic
`observed_map_of_observed` and `observed_bind_toBag`.
