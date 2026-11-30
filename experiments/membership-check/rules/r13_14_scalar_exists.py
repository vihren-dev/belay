"""Rules 13 and 14: scalar subqueries that pick one row, and EXISTS.

Rule 13: an uncorrelated pick in WHERE and in a result column (one alternative for each inner
row), a correlated pick (one part for each outer row), and picks shared by outer rows with equal
keys (block parts). Rule 14: EXISTS over WHERE over a described set, from the smallest and
largest size.
"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from r06_join_certain import denot_blocks
rng = random.Random(13)
def eq3(a, b): return None if a is None or b is None else a == b
def firsts(A): return {p[0] for p in set(itertools.permutations(A))} if A else {None}
def main() -> None:
    """Run the checks of this script and print their counts."""
    cnt = Counter(); coincide = Counter()
    for _ in range(1500):
        U = rand_bag(rng, rng.randint(0, 4), [0, 1, 2, None]); A = rand_bag(rng, rng.randint(0, 4), [0, 1, 2, 3, None])
        # (a) WHERE u.x = (pick) and as a result column
        bw = {canon([u for u in U if eq3(u, v) is True]) for v in firsts(A)}
        bc = {canon([(u, v) for u in U]) for v in firsts(A)}
        alts = set(A) if A else {None}
        assert bw == {canon([u for u in U if eq3(u, v) is True]) for v in alts}; cnt['13a WHERE'] += 1
        assert bc == {canon([(u, v) for u in U]) for v in alts}; cnt['13a column'] += 1
        if len(bw) < len(alts): coincide['13a WHERE alternatives coincide'] += 1
        if len(bc) < len(alts): coincide['13a column alternatives coincide (only when U empty)'] += 1; assert not U
    for _ in range(1500):
        # (b) correlated: outer rows (x, y); inner rows (x, val); A(u) = vals with inner.x = u.x
        U = canon([(rng.randint(0, 2), rng.choice([0, 1, None])) for _ in range(rng.randint(0, 4))])
        I = canon([(rng.randint(0, 2), rng.choice([0, 1, None])) for _ in range(rng.randint(0, 4))])
        A = lambda u: canon([v for x, v in I if x == u[0]])
        col_b, wh_b = set(), set()
        for picks in itertools.product(*[firsts(A(u)) for u in U]):
            col_b.add(canon([(u, p) for u, p in zip(U, picks)]))
            wh_b.add(canon([u for u, p in zip(U, picks) if eq3(u[1], p) is True]))
        col_parts = [P(sorted({(u, v) for v in (A(u) or (None,))}, key=key), 1, 1) for u in U]
        def lohi(u):
            res = [eq3(u[1], v) is True for v in (A(u) or (None,))]; return (1 if all(res) else 0), (1 if any(res) else 0)
        wh_parts = [P((u,), *lohi(u)) for u in U]
        assert col_b == denot(col_parts); cnt['13b column'] += 1
        assert wh_b == denot(wh_parts); cnt['13b WHERE'] += 1
        # (c) shared pick: key = whole outer row, then key = correlated column u.x only
        for keyf, nm in ((lambda u: u, 'row'), (lambda u: u[0], 'x')):
            groups = defaultdict(list)
            for u in U: groups[keyf(u)].append(u)
            gk = sorted(groups, key=key)
            col_c, wh_c = set(), set()
            for picks in itertools.product(*[firsts(A(groups[g][0])) for g in gk]):
                pk = dict(zip(gk, picks))
                col_c.add(canon([(u, pk[keyf(u)]) for u in U])); wh_c.add(canon([u for u in U if eq3(u[1], pk[keyf(u)]) is True]))
            colp = [([canon([(u, v) for u in groups[g]]) for v in sorted(set(A(groups[g][0]) or (None,)), key=key)], 1, 1) for g in gk]
            assert col_c == denot_blocks(colp); cnt[f'13c column key={nm}'] += 1
            # WHERE with key = x: rows of the group pass/fail together only when they share y; general: blocks per pick value
            whp = [([canon([u for u in groups[g] if eq3(u[1], v) is True]) for v in sorted(set(A(groups[g][0]) or (None,)), key=key)], 1, 1) for g in gk]
            assert wh_c == denot_blocks(whp); cnt[f'13c WHERE key={nm}'] += 1
    # 14: EXISTS over WHERE p over parts
    for _ in range(2000):
        parts = [rand_part(rng, 3, [0, 1, 2, None], maxF=1) for _ in range(rng.randint(1, 3))]
        tv = {v: rng.random() < .5 for v in [0, 1, 2, None]}
        brute = {len([x for x in c if tv[x]]) > 0 for c in denot(parts)}
        mn = mx = 0
        for T, F, lo, hi in parts:
            Pn = sum(1 for x in T if tv[x]); Fn = F + len(T) - Pn; mn += max(0, lo - Fn); mx += min(hi, Pn)
        closed = ({True} if mx >= 1 else set()) | ({False} if mn == 0 else set())
        assert brute == closed; cnt['14 EXISTS'] += 1
    print(dict(cnt)); print(dict(coincide))


if __name__ == "__main__":
    main()
