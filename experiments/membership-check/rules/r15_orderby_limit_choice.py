"""Rule 15: `ORDER BY key LIMIT k` over a chosen sub-bag.

One part of fixed size: a counting test on the keys of the rows left out. Several parts, with
hidden rows (rows that an earlier step removed, which still count for the size bounds of their
part): membership by flow. Both are checked against brute force. NULL sorts before every number
in ascending order, as in SQLite; the keys include a negative integer. The brute force sorts
with `null_first_le`, written apart from the sort key `sk` of the checks, and a hand case checks
NULL against -2.
"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
rng = random.Random(15)


def sk(row: tuple[int | None, int]) -> tuple[int, int]:
    """The sort key of a row for the checks: NULL ranks before every integer."""
    return (0, 0) if row[0] is None else (1, row[0])


def null_first_le(a: int | None, b: int | None) -> bool:
    """The order of the brute force, stated case by case: NULL is not after anything, a number is
    after NULL, and numbers compare as numbers."""
    if a is None: return True
    if b is None: return False
    return a <= b


def topk_img(B: Bag, k: int) -> set[Bag]:
    """The bags of the first min(k, |B|) rows of each arrangement of B that is sorted by key."""
    out = set(); kk = min(k, len(B))
    for p in set(itertools.permutations(B)):
        if all(null_first_le(p[i][0], p[i + 1][0]) for i in range(len(p) - 1)): out.add(canon(p[:kk]))
    return out


def member_one(r: Bag, T: Bag, m: int, k: int) -> bool:
    """Whether r is a permitted result over one part (T, m, m): r is a sub-bag of size
    min(k, m), and enough rows of T - r have a key at least the largest key of r."""
    if bag_minus(T, r) is None or len(r) != min(k, m) or m > len(T): return False
    if not r: return True
    K = max(sk(x) for x in r)
    return sum(1 for x in bag_minus(T, r) if sk(x) >= K) >= m - len(r)
def member_multi(r: Bag, parts: Sequence[Part], k: int) -> bool:
    """Whether some visible bag c of the parts has r as its first min(k, |c|) rows: r is a
    sub-bag of c, and the rows of c - r have a key at least the largest key of r. A flow: the
    rows of r, the extra visible rows (source X), and the hidden rows of each part (at most F)
    fill the size bounds of each part."""
    K = max((sk(x) for x in r), default=(-1, 0)); rc = Counter(r); E: list[Edge] = []
    for v, mlt in rc.items(): E.append(('S', ('r', key(v)), mlt, mlt))
    extra_cap = 0 if len(r) < k else None          # |r| < k forces c = r
    if not r and k > 0: extra_cap = 0              # r empty with k>0 forces c empty
    E.append(('S', 'X', 0, extra_cap))
    for i, (T, F, lo, hi) in enumerate(parts):
        for v, mlt in Counter(T).items():
            node = ('pv', i, key(v))
            if rc[v]: E.append((('r', key(v)), node, 0, None))
            if sk(v) >= K: E.append(('X', node, 0, None))
            E.append((node, ('p', i), 0, mlt))
        if F: E.append(('S', ('p', i), 0, F))
        E.append((('p', i), 'T', lo, hi))
    E.append(('T', 'S', 0, None))
    if len(r) > k: return False
    return circulation_feasible(E)
def main() -> None:
    """Run the checks of this script and print their counts."""
    cnt = Counter()
    assert topk_img(((-2, 0), (None, 0)), 1) == {((None, 0),)}; cnt['15 NULL before -2'] += 1
    assert member_one(((None, 0),), ((-2, 0), (None, 0)), 2, 1) and not member_one(((-2, 0),), ((-2, 0), (None, 0)), 2, 1)
    rows = [(kk, p) for kk in (None, -2, 0, 1) for p in (0, 1)]
    for _ in range(1500):
        T = canon([rng.choice(rows) for _ in range(rng.randint(0, 6))]); m = rng.randint(0, len(T)); k = rng.randint(0, 6)
        img = set().union(*[topk_img(B, k) for B in subbags(T, m, m)])
        for r in subbags(T):
            assert (r in img) == member_one(r, T, m, k), (r, T, m, k); cnt['15 one part membership checks'] += 1
        cnt['15 one part instances'] += 1
    for _ in range(600):
        parts = [rand_part(rng, 3, rows, maxF=2) for _ in range(rng.randint(1, 3))]
        if any(F for _, F, _, _ in parts): cnt['15 multi-part instances with hidden rows'] += 1
        k = rng.randint(0, 5)
        img = set().union(*[topk_img(B, k) for B in denot(parts)])
        for r in subbags(canon([x for p in parts for x in p[0]])):
            assert (r in img) == member_multi(r, parts, k), (r, parts, k); cnt['15 multi-part membership checks'] += 1
        cnt['15 multi-part instances'] += 1
    print(dict(cnt))


if __name__ == "__main__":
    main()
