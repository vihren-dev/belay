"""Rule 8: `LIMIT k` without `ORDER BY` over (WHERE over) a described set.

The result is exact as the union of two descriptions: fewer than `k` visible rows, or exactly
`k`. One part gives one description. The script counts images outside the family and prints
the smallest one and a hand example.
"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from collections.abc import Callable
rng = random.Random(8)
DOM = [0, 1, 2, None]
def limit_img(D: set[Bag], k: int) -> set[Bag]:
    """The results of LIMIT k without ORDER BY over each bag of D, by brute force."""
    return {s for c in D for s in subbags(c, min(k, len(c)), min(k, len(c)))}

def transfer(parts: Sequence[Part], keep: Callable[[Row], bool], k: int) -> list[tuple[list[Part], list[Global]]]:
    """Rule 8: WHERE keep, then LIMIT k, over a description: a list of (parts, globals) whose
    sets together are the output."""
    fil = []
    for T, F, lo, hi in parts:
        Pv = canon([x for x in T if keep(x)]); fil.append((Pv, F + len(T) - len(Pv), lo, hi))
    plain = [(Pv, 0, max(0, lo - Fh), min(hi, len(Pv))) for Pv, Fh, lo, hi in fil]
    A = (plain, [('visible', 0, k - 1)]) if k >= 1 else None
    B = ([(Pv, 0, 0, min(hi, len(Pv))) for Pv, Fh, lo, hi in fil], [('visible', k, k)])
    # B needs: visible >= k achievable; with r_i <= min(hi_i,|P_i|) and sum = k this is automatic
    return [x for x in (A, B) if x]

def main() -> None:
    """Run the checks of this script and print their counts."""
    cnt = Counter(); best = None
    for _ in range(2000):
        parts = [rand_part(rng, 3, DOM, maxF=1) for _ in range(rng.randint(1, 3))]
        tv = {v: rng.random() < .6 for v in DOM}; keep = lambda x: tv[x]; k = rng.randint(0, 5)
        img = limit_img({canon([x for x in c if keep(x)]) for c in denot(parts)}, k)
        out = set().union(*[denot(p, g) for p, g in transfer(parts, keep, k)])
        assert img == out, (parts, tv, k, sorted(img, key=key), sorted(out, key=key)); cnt['two-branch union exact'] += 1
        if len(parts) == 1:
            Pv, Fh, lo, hi = transfer(parts, keep, 10 ** 6)[0][0][0]
            assert img == denot([(Pv, 0, min(k, lo), min(k, hi))]); cnt['one part: (T^p, min(k,lo\'), min(k,hi\'))'] += 1
        v = mnat_violation(img)
        if v:
            cnt['image not M-nat => not in parts+hidden+global family'] += 1
            sz = sum(len(p[0]) + p[1] for p in parts)
            if best is None or sz < best[0]: best = (sz, parts, {x: tv[x] for x in DOM}, k, sorted(img, key=key), v)
    print(dict(cnt)); print("smallest:", best)
    # The hand example: parts ({a},1,1), ({b,b},0,2), LIMIT 2
    D = denot([P(('a',), 1, 1), P(('b', 'b'), 0, 2)]); img = limit_img(D, 2)
    print("hand example image", sorted(img, key=key), "violation", mnat_violation(img))


if __name__ == "__main__":
    main()
