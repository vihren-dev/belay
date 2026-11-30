"""Rules 3, 4 and 5: WHERE, a row map and UNION ALL keep the description exact.

Rule 3: WHERE over a description, also with a constraint on the total size (then with hidden
rows). Rule 4: a row map (projection, scalar functions); membership of a bag by flow
(`member_flow`) agrees with the brute-force set. Rule 5: UNION ALL of two descriptions without a
global constraint is the concatenation of the parts. Rule 5b: when each operand has its own
total-size constraint, the union keeps each constraint over the parts of its operand (two
scopes), and membership by flow with one node for each scope agrees with brute force; one
constraint over all parts would lose the quota of each operand, and the script counts the cases
in which it does. The last loop checks that each description of the family has the exchange
property.
"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from collections.abc import Callable
rng = random.Random(3)
DOM = [0, 1, 2, 3, None]

Scope = tuple[frozenset[int], int, int]
"""A total-size constraint (part indices, L, H) over some of the parts of a description."""


def denot_scoped(parts: Sequence[Part], scopes: Sequence[Scope]) -> set[Bag]:
    """The visible bags of the parts whose chosen sizes meet each scoped total constraint."""
    out = set()
    for combo in itertools.product(*[part_options(*p) for p in parts]):
        if all(L <= sum(len(combo[i][0]) + combo[i][1] for i in ix) <= H for ix, L, H in scopes):
            out.add(canon([x for a, h in combo for x in a]))
    return out


def member_flow_scoped(r: Bag, parts: Sequence[Part], scopes: Sequence[Scope]) -> bool:
    """Membership of r by circulation, for scopes that are disjoint and cover all parts: each
    part sends its rows to the node of its scope, which bounds their total."""
    rc = Counter(r); E: list[Edge] = []
    for v, m in rc.items(): E.append(('S', ('r', key(v)), m, m))
    scope_of = {i: j for j, (ix, _, _) in enumerate(scopes) for i in ix}
    for i, (vis, F, lo, hi) in enumerate(parts):
        vc = Counter(vis)
        for v, m in rc.items():
            if vc[v]: E.append((('r', key(v)), ('p', i), 0, vc[v]))
        if F: E.append(('S', ('p', i), 0, F))
        E.append((('p', i), ('g', scope_of[i]), lo, hi))
    for j, (_, L, H) in enumerate(scopes): E.append((('g', j), 'T', L, H))
    E.append(('T', 'S', 0, None))
    return circulation_feasible(E)


def where_part(part: Part, keep: Callable[[Row], bool]) -> Part:
    """WHERE over one part, without hidden rows: the kept rows, with the lower bound reduced
    by the rows that the filter removes. Exact only without a global constraint."""
    vis, F, lo, hi = part
    Pv = canon([x for x in vis if keep(x)]); Fn = F + len(vis) - len(Pv)
    return (Pv, 0, max(0, lo - Fn), min(hi, len(Pv)))           # plain (no hidden) output
def where_part_hidden(part: Part, keep: Callable[[Row], bool]) -> Part:
    """WHERE over one part: the kept rows, and each removed row as a hidden row."""
    vis, F, lo, hi = part
    Pv = canon([x for x in vis if keep(x)]); return (Pv, F + len(vis) - len(Pv), lo, hi)

def rand_pred(rng: random.Random) -> Callable[[Row], bool]:
    """A random predicate with SQL three-valued results; a row passes only on true."""
    tv = {v: rng.choice([True, False, None]) for v in DOM}       # 3VL: NULL result dropped
    return lambda x: tv[x] is True

def main() -> None:
    """Run the checks of this script and print their counts."""
    cnt = Counter()
    # 3a/3b: several parts, no global: per-part transfer exact
    for _ in range(1500):
        parts = [rand_part(rng, 4, DOM) for _ in range(rng.randint(1, 3))]; keep = rand_pred(rng)
        img = {canon([x for x in c if keep(x)]) for c in denot(parts)}
        assert img == denot([where_part(p, keep) for p in parts]); cnt['3 no-global'] += 1
        # also hidden-capacity variant equals
        assert img == denot([where_part_hidden(p, keep) for p in parts]); cnt['3 hidden'] += 1
    # 3c: with a global total constraint: hidden version exact; search plain counterexample
    cex = None
    for _ in range(1500):
        parts = [rand_part(rng, 3, DOM) for _ in range(rng.randint(1, 3))]; keep = rand_pred(rng)
        tot_hi = sum(p[3] for p in parts); kk = rng.randint(0, tot_hi); g = [('total', kk, kk)]
        img = {canon([x for x in c if keep(x)]) for c in denot(parts, g)}
        assert img == denot([where_part_hidden(p, keep) for p in parts], g); cnt['3 global hidden'] += 1
        v = mnat_violation(img)
        if v and (cex is None or sum(len(p[0]) for p in parts) < cex[0]):
            cex = (sum(len(p[0]) for p in parts), parts, {x: keep(x) for x in DOM}, kk, sorted(img), v)
    print("3 global plain-not-representable (M-nat violation) example:", cex)

    # Rule 4: map f, and flow membership with overlapping parts, globals and hidden rows
    for _ in range(1500):
        parts = [rand_part(rng, 4, [0, 1, 2, 3, 4], maxF=1) for _ in range(rng.randint(1, 3))]
        fm = {v: rng.choice('ab') for v in [0, 1, 2, 3, 4]}
        mapped = [(canon([fm[x] for x in T]), F, lo, hi) for T, F, lo, hi in parts]
        g = []
        if rng.random() < .5:
            a = rng.randint(0, 6); g = [('total', a, a + rng.randint(0, 3))]
        img = {canon([fm[x] for x in c]) for c in denot(parts, g)}
        assert img == denot(mapped, g); cnt['4 map'] += 1
        allrows = canon([x for T, *_ in mapped for x in T])
        for r in subbags(allrows) + [('a',) * 6]:
            assert (r in img) == member_flow(r, mapped, g), (r, mapped, g); cnt['4 flow-membership checks'] += 1
    # Rule 5: UNION ALL = concatenation
    for _ in range(500):
        A = [rand_part(rng, 3, DOM) for _ in range(rng.randint(1, 2))]; B = [rand_part(rng, 3, DOM) for _ in range(rng.randint(1, 2))]
        img = {canon(a + b) for a in denot(A) for b in denot(B)}
        assert img == denot(A + B); cnt['5'] += 1
    # Rule 5b: each operand with its own total-size constraint
    for _ in range(800):
        A = [rand_part(rng, 3, DOM, maxF=1) for _ in range(rng.randint(1, 2))]
        B = [rand_part(rng, 3, DOM, maxF=1) for _ in range(rng.randint(1, 2))]
        ga = rng.randint(0, sum(p[3] for p in A)); gb = rng.randint(0, sum(p[3] for p in B))
        ga2, gb2 = ga + rng.randint(0, 1), gb + rng.randint(0, 1)
        img = {canon(a + b) for a in denot(A, [('total', ga, ga2)]) for b in denot(B, [('total', gb, gb2)])}
        scopes = [(frozenset(range(len(A))), ga, ga2), (frozenset(range(len(A), len(A) + len(B))), gb, gb2)]
        assert img == denot_scoped(A + B, scopes); cnt['5b scoped'] += 1
        for r in subbags(canon([x for p in A + B for x in p[0]])):
            assert (r in img) == member_flow_scoped(r, A + B, scopes), (r, A, B, scopes); cnt['5b scoped flow-membership checks'] += 1
        if img != denot(A + B, [('total', ga + gb, ga2 + gb2)]): cnt['5b one global over all parts differs'] += 1
    # M-natural exchange holds for random family members (overlapping parts, hidden, one global)
    for _ in range(1500):
        parts = [rand_part(rng, 3, [0, 1, 2], maxF=2) for _ in range(rng.randint(1, 3))]
        g = [] if rng.random() < .3 else [('total', (a := rng.randint(0, 5)), a + rng.randint(0, 2))]
        D = denot(parts, g)
        assert mnat_violation(D) is None, (parts, g); cnt['Mnat family'] += 1
    print(dict(cnt))


if __name__ == "__main__":
    main()
