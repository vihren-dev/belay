"""Rules 13 and 14: scalar subqueries that pick one row, and EXISTS.

Rule 13a: an uncorrelated pick in WHERE and in a result column: one alternative for each row
that can come first. Without ORDER BY in the subquery, that is each inner row; with an ORDER BY
on a key, each row of the first tie group; NULL when the inner result is empty. Rule 13c: a
correlated pick. The model gives one answer for each subquery and outer row values (ADR 0035
D5), so outer rows with equal values share the pick: one block part for each distinct outer
context, whose blocks are the rows of all outer rows of that context for one pick. The script
checks it with the whole outer row as the context (the model), and with only the correlated
column as the context. Rule 14: EXISTS over WHERE over a described set (plain family with hidden
rows, no global constraint), from the smallest and largest size.
"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from r06_join_certain import denot_blocks
rng = random.Random(13)


def eq3(a: Row, b: Row) -> bool | None:
    """SQL equality with three-valued logic: NULL when one side is NULL."""
    return None if a is None or b is None else a == b


def firsts(A: Bag) -> set[Row]:
    """The first row of each arrangement of A, or NULL when A is empty: the brute force of a
    scalar subquery without ORDER BY."""
    return {p[0] for p in set(itertools.permutations(A))} if A else {None}


def firsts_ordered(A: Bag) -> set[Row]:
    """The first value of each arrangement of the rows (key, value) of A that is sorted by key,
    or NULL when A is empty: the brute force of a scalar subquery with ORDER BY key."""
    if not A: return {None}
    out = set()
    for p in set(itertools.permutations(A)):
        if all(p[i][0] <= p[i + 1][0] for i in range(len(p) - 1)): out.add(p[0][1])
    return out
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
        # (a') the subquery has ORDER BY on a key: the alternatives are the first tie group
        O = canon([(rng.randint(0, 2), rng.choice([0, 1, 2, 3, None])) for _ in range(rng.randint(0, 4))])
        first_group = {v for kk, v in O if kk == min(k2 for k2, _ in O)} if O else {None}
        assert firsts_ordered(O) == first_group; cnt['13a ORDER BY: first tie group'] += 1
    for _ in range(1500):
        # (b) correlated: outer rows (x, y); inner rows (x, val); A(u) = vals with inner.x = u.x
        U = canon([(rng.randint(0, 2), rng.choice([0, 1, None])) for _ in range(rng.randint(0, 4))])
        I = canon([(rng.randint(0, 2), rng.choice([0, 1, None])) for _ in range(rng.randint(0, 4))])
        A = lambda u: canon([v for x, v in I if x == u[0]])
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
