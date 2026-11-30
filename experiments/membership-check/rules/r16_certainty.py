"""Rule 16: cheap tests for "the step has exactly one permitted result".

For DISTINCT (rule 10), `count(x)`, `min`, `max`, integer `sum` without NULLs, `GROUP BY` with
`count(*)`, `IN` and `NOT IN` (rule 12) and `ORDER BY … LIMIT` (rule 15) over a chosen sub-bag,
each test is compared with the size of the brute-force set.
"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from collections.abc import Callable
from r09_10_distinct import distinct_ops, rule10_closed
from r11_aggregates import agg_closed, gb_closed
from r12_in_subquery import brute as in_brute
from r15_orderby_limit_choice import topk_img, sk
def main() -> None:
    """Run the checks of this script and print their counts."""
    rng = random.Random(16); cnt = Counter()
    cls = lambda x: x // 2
    def classes(T: Sequence[int], c: Callable[[int], int] = cls) -> dict[int, list[int]]:
        """The rows of T by class."""
        d: defaultdict[int, list[int]] = defaultdict(list)
        for x in T: d[c(x)].append(x)
        return d
    # 10 DISTINCT over (T,k,k)
    def cert10(T: Bag, k: int) -> bool:
        """Whether DISTINCT over the k-sub-bags of T has one result."""
        n = len(T); by = classes(T)
        return k == 0 or all(n - len(v) < k and len(set(v)) == 1 for v in by.values())
    for _ in range(1500):
        T = rand_bag(rng, rng.randint(0, 7), range(6)); k = rng.randint(0, len(T))
        assert (len(rule10_closed(T, k)) == 1) == cert10(T, k), (T, k); cnt['10'] += 1
    # 11 count(x), min, max, sum (no NULLs), group-by count
    def cert_min(T: Bag, k: int, sign: int) -> bool:
        """Whether min (sign 1) or max (sign -1) over the k-sub-bags of T has one result."""
        if k == 0: return True
        N = sum(x is None for x in T); nn = [x for x in T if x is not None]; n = len(T)
        if not nn: return True
        if N >= k: return False
        ext = min(cls(x) for x in nn) if sign > 0 else max(cls(x) for x in nn)
        G = [x for x in nn if cls(x) == ext]
        return len(G) > n - k and len(set(G)) == 1
    for _ in range(3000):
        T = rand_bag(rng, rng.randint(0, 7), [0, 1, 2, 3, 4, 5, None]); k = rng.randint(0, len(T))
        a = agg_closed(T, k); N = sum(x is None for x in T); n = len(T)
        assert (len(a['count']) == 1) == (max(0, k - N) == min(k, n - N)); cnt['11 count(x)'] += 1
        assert (len(a['min']) == 1) == cert_min(T, k, +1), (T, k, a['min']); cnt['11 min'] += 1
        assert (len(a['max']) == 1) == cert_min(T, k, -1), (T, k, a['max']); cnt['11 max'] += 1
    for _ in range(1500):
        T = rand_bag(rng, rng.randint(0, 7), [0, 1, 2, 3]); k = rng.randint(0, len(T))
        sums = {sum(c) for c in subbags(T, k, k)}
        assert (len(sums) == 1) == (k in (0, len(T)) or len(set(T)) <= 1); cnt['11 sum no NULL'] += 1
        T2 = rand_bag(rng, rng.randint(0, 7), range(6)); k2 = rng.randint(0, len(T2)); by = classes(T2)
        c = k2 == 0 or ((len(by) == 1 or k2 == len(T2)) and all(len(set(v)) == 1 for v in by.values()))
        assert (len(gb_closed(T2, k2)) == 1) == c, (T2, k2); cnt['11 group by count'] += 1
    # 12 IN / NOT IN with NULLs, classes x//2
    def cert12(U: Bag, T: Bag, k: int, neg: bool) -> bool:
        """Whether IN (NOT IN when neg) over the k-sub-bags of T has one result."""
        if k == 0: return True
        V = {cls(u) for u in U if u is not None}
        if not neg:
            n = len(T); by = classes([x for x in T if x is not None])
            return all(n - len(by[v]) < k for v in V if v in by)
        N = sum(x is None for x in T); Tn = [x for x in T if x is not None]; n2 = len(Tn)
        if k > n2: return True                       # only the NULL-containing branch: result empty
        by = classes(Tn); Vp = [v for v in V if v in by]
        if not all(n2 - len(by[v]) < k for v in Vp): return False
        X = [u for u in U if u is not None and cls(u) not in Vp]
        return N == 0 or not X
    for _ in range(3000):
        dom = [0, 1, 2, 3, 4, None]
        T = rand_bag(rng, rng.randint(0, 6), dom); U = rand_bag(rng, rng.randint(0, 5), dom); k = rng.randint(0, len(T))
        for neg in (False, True):
            assert (len(in_brute(U, T, k, neg, cls)) == 1) == cert12(U, T, k, neg), (U, T, k, neg); cnt['12 ' + ('NOT IN' if neg else 'IN')] += 1
    # 15 ORDER BY key LIMIT k over (T,m,m)
    def cert15(T: Bag, m: int, k: int) -> bool:
        """Whether ORDER BY key LIMIT k over the m-sub-bags of T has one result."""
        kk = min(k, m); p = len(T) - m
        if kk == 0: return True
        s = sorted(T, key=sk)
        if p == 0:
            if kk == len(s): return True
            K = sk(s[kk - 1])
            if sk(s[kk]) != K: return True
            return len({x for x in s if sk(x) == K}) == 1
        G = [x for x in s if sk(x) == sk(s[0])]
        return len(G) >= kk + p and len(set(G)) == 1
    rows = [(kk, pp) for kk in (None, 0, 1, 2) for pp in (0, 1)]
    for _ in range(2000):
        T = canon([rng.choice(rows) for _ in range(rng.randint(0, 6))]); m = rng.randint(0, len(T)); k = rng.randint(0, 6)
        img = set().union(*[topk_img(B, k) for B in subbags(T, m, m)])
        assert (len(img) == 1) == cert15(T, m, k), (T, m, k, img); cnt['15'] += 1
    print(dict(cnt))


if __name__ == "__main__":
    main()
