"""Rule 11: aggregates over a chosen sub-bag of size `k` (one part `(T, k, k)`).

Closed formulas for `count(*)`, `count(x)`, `min` and `max` (representatives of a class), a
dynamic program for integer `sum` (subset sum with NULLs), and the permitted `(key, count)`
results of `GROUP BY g` with `count(*)`, each against brute force.
"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
rng = random.Random(11)
cls = lambda x: x // 2           # equal-but-different classes for min/max/group key
def agg_brute(c):
    nn = [x for x in c if x is not None]
    res = {'count*': {len(c)}, 'count': {len(nn)}}
    if not nn: res['min'] = res['max'] = {None}
    else:
        lo = min(cls(x) for x in nn); hi = max(cls(x) for x in nn)
        res['min'] = {x for x in nn if cls(x) == lo}; res['max'] = {x for x in nn if cls(x) == hi}
    return res
def agg_closed(T, k):
    N = sum(x is None for x in T); nn = [x for x in T if x is not None]; n = len(T)
    out = {'count*': {k}, 'count': set(range(max(0, k - N), min(k, n - N) + 1))}
    for name, ge in (('min', lambda a, b: a >= b), ('max', lambda a, b: a <= b)):
        s = set()
        if k == 0 or N >= k: s.add(None)
        if k >= 1:
            for v in set(nn):
                if sum(1 for t in nn if ge(cls(t), cls(v))) + N >= k: s.add(v)
        out[name] = s
    return out
def sum_closed(T, k):
    """DP over (j nonnull chosen, sum): pseudo-polynomial."""
    N = sum(x is None for x in T); nn = [x for x in T if x is not None]
    dp = {(0, 0)}
    for x in nn: dp |= {(j + 1, s + x) for j, s in dp}
    out = set()
    for j, s in dp:
        if j <= k and k - j <= N: out.add(None if j == 0 else s)
    return out

# GROUP BY g: SELECT g, count(*)
def gb_closed(T, k):
    by = defaultdict(list)
    for x in T: by[cls(x)].append(x)
    out = set(); G = sorted(by)
    for K in itertools.chain.from_iterable(itertools.combinations(G, j) for j in range(len(G) + 1)):
        for cs in itertools.product(*[range(1, len(by[g]) + 1) for g in K]):
            if sum(cs) == k:
                for reps in itertools.product(*[sorted(set(by[g])) for g in K]):
                    out.add(canon(zip(reps, cs)))
    return out

def main() -> None:
    """Run the checks of this script and print their counts."""
    cnt = Counter()
    for _ in range(3000):
        T = rand_bag(rng, rng.randint(0, 7), [0, 1, 2, 3, 4, 5, None]); k = rng.randint(0, len(T))
        br = defaultdict(set); sums = set()
        for c in subbags(T, k, k):
            for a, v in agg_brute(c).items(): br[a] |= v
            nn = [x for x in c if x is not None]; sums.add(sum(nn) if nn else None)
        assert dict(br) == agg_closed(T, k), (T, k, dict(br), agg_closed(T, k)); cnt['count*,count,min,max'] += 1
        assert sums == sum_closed(T, k); cnt['sum (k-subset-sum with NULLs)'] += 1
    for _ in range(1500):
        T = rand_bag(rng, rng.randint(0, 7), range(6)); k = rng.randint(0, len(T))
        br = set()
        for c in subbags(T, k, k):
            by = defaultdict(list)
            for x in c: by[cls(x)].append(x)
            G = sorted(by)
            for reps in itertools.product(*[sorted(set(by[g])) for g in G]):
                br.add(canon((rep, len(by[g])) for rep, g in zip(reps, G)))
        assert br == gb_closed(T, k), (T, k); cnt['group by count'] += 1
    print(dict(cnt))


if __name__ == "__main__":
    main()
