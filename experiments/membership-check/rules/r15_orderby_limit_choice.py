"""Rule 15: `ORDER BY key LIMIT k` over a chosen sub-bag.

One part: a counting test on the keys of the rows left out. Several parts: membership by flow.
Both are checked against brute force; NULL sorts first, as in SQLite.
"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
rng = random.Random(15)
sk = lambda row: -1 if row[0] is None else row[0]          # SQLite: NULL sorts first ascending
def topk_img(B, k):
    out = set(); kk = min(k, len(B))
    for p in set(itertools.permutations(B)):
        if all(sk(p[i]) <= sk(p[i + 1]) for i in range(len(p) - 1)): out.add(canon(p[:kk]))
    return out
def member_one(r, T, m, k):
    if bag_minus(T, r) is None or len(r) != min(k, m) or m > len(T): return False
    if not r: return True
    K = max(sk(x) for x in r)
    return sum(1 for x in bag_minus(T, r) if sk(x) >= K) >= m - len(r)
def member_multi(r, parts, k):
    """exists c in denot: r subbag of c, |r| = min(k,|c|), rows of c - r have key >= max key of r."""
    K = max((sk(x) for x in r), default=-99); rc = Counter(r); E = []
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
        E.append((('p', i), 'T', lo, hi))
    E.append(('T', 'S', 0, None))
    if len(r) > k: return False
    return circulation_feasible(E)
def main() -> None:
    """Run the checks of this script and print their counts."""
    cnt = Counter()
    rows = [(kk, p) for kk in (None, 0, 1, 2) for p in (0, 1)]
    for _ in range(1500):
        T = canon([rng.choice(rows) for _ in range(rng.randint(0, 6))]); m = rng.randint(0, len(T)); k = rng.randint(0, 6)
        img = set().union(*[topk_img(B, k) for B in subbags(T, m, m)])
        for r in subbags(T):
            assert (r in img) == member_one(r, T, m, k), (r, T, m, k); cnt['15 one part membership checks'] += 1
        cnt['15 one part instances'] += 1
    for _ in range(600):
        parts = [(canon([rng.choice(rows) for _ in range(rng.randint(0, 3))]), 0, 0, 0) for _ in range(rng.randint(1, 3))]
        parts = [(T, 0, (lo := rng.randint(0, len(T))), rng.randint(lo, len(T))) for T, *_ in parts]
        k = rng.randint(0, 5)
        img = set().union(*[topk_img(B, k) for B in denot(parts)])
        for r in subbags(canon([x for p in parts for x in p[0]])):
            assert (r in img) == member_multi(r, parts, k), (r, parts, k); cnt['15 multi-part membership checks'] += 1
        cnt['15 multi-part instances'] += 1
    print(dict(cnt))


if __name__ == "__main__":
    main()
