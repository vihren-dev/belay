"""Rule 6: a join of a described set with a certain source, inner and left.

The join is exact as parts whose members are blocks (the joined rows of one source row). A
hidden row of a part joins nothing that a later step shows, so it is an empty block. Membership
is polynomial (flow) when the result keeps all columns of the chosen row. A lossy projection
after the join is the projected blocks; its membership is an exact-cover question (record, 2d),
for which this script has no polynomial check. The parts have hidden rows in a part of the
cases. The last part prints two hand instances: two choices give one result, and a greedy
membership test fails.
"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from collections.abc import Callable
rng = random.Random(6)

BlockPart = tuple[list[Bag], int, int]
"""A part whose members are blocks: (blocks, lo, hi); choose between lo and hi of the blocks."""


def denot_blocks(parts: Sequence[BlockPart]) -> set[Bag]:
    """The bags that block parts permit: the union of the chosen blocks, by enumeration."""
    opts = [subbags(blocks, lo, hi) for blocks, lo, hi in parts]
    return {canon([x for ch in combo for b in ch for x in b]) for combo in itertools.product(*opts)}

def join_blocks(parts: Sequence[Part], U: Bag, th: Callable[[Row, Row], bool], left: bool) -> list[BlockPart]:
    """The block parts of the join of each part with the certain source U on th: one block of
    joined rows for each visible row, and one empty block for each hidden row."""
    out = []
    for T, F, lo, hi in parts:
        bl = [()] * F
        for t in T:
            J = canon([(t, u) for u in U if th(t, u)])
            bl.append(J if (J or not left) else ((t, None),))
        out.append((bl, lo, hi))
    return out

def member_allcols(r: Bag, parts: Sequence[Part], U: Bag, th: Callable[[Row, Row], bool], left: bool) -> bool:
    """Polynomial membership when all columns are kept: blocks of distinct t are disjoint."""
    rt = defaultdict(list)
    for row in r: rt[row[0]].append(row)
    vis_ct = Counter()
    J = lambda t: canon([(t, u) for u in U if th(t, u)]) or (((t, None),) if left else ())
    for t, rows in rt.items():
        Jt = J(t)
        if not Jt: return False
        m, rem = divmod(len(rows), len(Jt))
        if rem or canon(rows) != canon(list(Jt) * m): return False
        vis_ct[t] = m
    newparts = []
    for T, F, lo, hi in parts:
        vis = canon([t for t in T if J(t)]); newparts.append((vis, F + len(T) - len(vis), lo, hi))
    return member_flow(canon(list(vis_ct.elements())), newparts)

def main() -> None:
    """Run the checks of this script and print their counts."""
    cnt = Counter()
    for _ in range(1500):
        parts = [rand_part(rng, 3, [0, 1, 2, 3], maxF=2) for _ in range(rng.randint(1, 2))]
        if any(F for _, F, _, _ in parts): cnt['instances with hidden rows'] += 1
        U = rand_bag(rng, rng.randint(0, 3), ['x', 'y', 'z']); rel = {(t, u): rng.random() < .5 for t in range(4) for u in 'xyz'}
        th = lambda t, u: rel[(t, u)]
        for left in (False, True):
            brute = set()
            for c in denot(parts):
                rows = []
                for t in c:
                    m = [(t, u) for u in U if th(t, u)]
                    rows += m if (m or not left) else [(t, None)]
                brute.add(canon(rows))
            bp = join_blocks(parts, U, th, left)
            assert brute == denot_blocks(bp); cnt['join=blocks ' + ('left' if left else 'inner')] += 1
            cand = set(brute) | {canon(list(b) + list(b)) for b in brute} | {()}
            for r in cand:
                assert (r in brute) == member_allcols(r, parts, U, th, left); cnt['allcols membership checks'] += 1
            # projection to u only (lossy): image equals block-wise projection
            pi = lambda row: row[1]
            brute_p = {canon([pi(x) for x in b]) for b in brute}
            bpp = [([canon([pi(x) for x in blk]) for blk in bl], lo, hi) for bl, lo, hi in bp]
            assert brute_p == denot_blocks(bpp); cnt['projection after join = projected blocks'] += 1
    print(dict(cnt))

    # Concrete instances (projection to u only).
    def greedy(r: Bag, parts: Sequence[BlockPart]) -> bool:
        """A greedy membership test: cover each row with the first block that fits."""
        rem = Counter(r); used = [Counter() for _ in parts]; counts = [0] * len(parts)
        for row in sorted(r, key=key):
            if rem[row] <= 0: continue
            done = False
            for i, (bl, lo, hi) in enumerate(parts):
                for b in sorted(set(bl), key=key):
                    if counts[i] < hi and used[i][b] < bl.count(b) and row in b and all(rem[x] >= c for x, c in Counter(b).items()):
                        for x in b: rem[x] -= 1
                        used[i][b] += 1; counts[i] += 1; done = True; break
                if done: break
            if not done: return False
        return all(counts[i] >= p[1] for i, p in enumerate(parts))
    # (a) two selections give the same bag: T = sets 1..4 LIMIT 2; incidence 1:{a,b} 2:{c} 3:{a} 4:{b,c}
    inc = {1: 'ab', 2: 'c', 3: 'a', 4: 'bc'}
    blocks = [canon(list(inc[t])) for t in (1, 2, 3, 4)]
    sel = [s for s in itertools.combinations(range(4), 2) if canon([x for i in s for x in blocks[i]]) == ('a', 'b', 'c')]
    print("same output from selections", [[(1, 2, 3, 4)[i] for i in s] for s in sel])
    # (b) greedy fails: sets 1:{b,c} 2:{a,b} 3:{c,d} LIMIT 2, candidate {a,b,c,d}
    inc = {1: 'bc', 2: 'ab', 3: 'cd'}
    bl = [canon(list(inc[t])) for t in (1, 2, 3)]
    part = [(bl, 2, 2)]
    print("member", ('a', 'b', 'c', 'd') in denot_blocks(part), "greedy(first block containing the first uncovered row)", greedy(('a', 'b', 'c', 'd'), part))
    # greedy in the order rows a,b,c,d picks for 'a' block {a,b} - make the order bite: candidate order by rarest-first is fine; use b first
    def greedy_order(r: Bag, parts: Sequence[BlockPart], order: str) -> bool:
        """The greedy test with a given order of the rows."""
        rem = Counter(r); cnt_ = 0
        for row in order:
            if rem[row] <= 0: continue
            bs = [b for b in parts[0][0] if row in b and all(rem[x] >= c for x, c in Counter(b).items())]
            if not bs: return False
            for x in bs[0]: rem[x] -= 1
            cnt_ += 1
        return cnt_ == parts[0][1]
    print("greedy with row order b,a,c,d and block order {b,c},{a,b},{c,d}:", greedy_order(('a', 'b', 'c', 'd'), part, 'bacd'))


if __name__ == "__main__":
    main()
