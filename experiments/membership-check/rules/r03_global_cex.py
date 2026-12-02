"""Rule 3 with a total-size constraint: search for a filtered set without a plain description.

The script looks for a WHERE image that no description without hidden rows gives, over every
partition of the visible rows into parts and every size constraint. It prints the smallest such
case or `None`. Optional arguments: the number of trials (300) and the largest number of visible
rows (4).
"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from collections.abc import Iterator
rng = random.Random(33)
def set_partitions(xs: list[Row]) -> Iterator[list[list[Row]]]:
    """Each partition of the list xs into blocks."""
    if not xs: yield []; return
    first, rest = xs[0], xs[1:]
    for p in set_partitions(rest):
        for i in range(len(p)): yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p
def representable(img: set[Bag], ground: list[Row]) -> bool:
    """Whether some description without hidden rows has exactly the bags img: one part for each
    block of a partition of the ground rows, with all bounds of each part, and one global
    constraint on the total size with all bounds."""
    for blocks in set_partitions(ground):
        for bounds in itertools.product(*[[(l, h) for l in range(len(T) + 1) for h in range(l, len(T) + 1)] for T in blocks]):
            mx = sum(h for _, h in bounds)
            for L in range(mx + 1):
                for H in range(L, mx + 1):
                    if denot([P(T, l, h) for T, (l, h) in zip(blocks, bounds)], [('total', L, H)]) == img: return True
    return False
def main() -> None:
    """Run the checks of this script and print their counts."""
    best = None; tested = 0
    for _ in range(int(sys.argv[1]) if len(sys.argv)>1 else 300):
        k = rng.randint(2, 4); parts = []; vals = iter('abcdefghij')
        for i in range(k):
            vis = canon([next(vals) for _ in range(rng.randint(0, 2))]); F = rng.randint(0, 2)
            lo = rng.randint(0, len(vis) + F); hi = rng.randint(lo, len(vis) + F); parts.append((vis, F, lo, hi))
        ground = [x for p in parts for x in p[0]]
        if len(ground) > int(sys.argv[2] if len(sys.argv)>2 else 4): continue
        tot = rng.randint(0, sum(p[3] for p in parts))
        img = denot(parts, [('total', tot, tot)]); tested += 1
        if not img: continue
        if not representable(img, ground):
            size = sum(len(p[0]) + p[1] for p in parts)
            if best is None or size < best[0]: best = (size, parts, tot, sorted(img))
    print("tested", tested, "smallest non-representable (vis,F_hidden,lo,hi), total:", best)


if __name__ == "__main__":
    main()
