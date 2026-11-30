"""Rules 3, 4 and 5: WHERE, a row map and UNION ALL keep the description exact.

Rule 3: WHERE over a description, also with a constraint on the total size (then with hidden
rows). Rule 4: a row map (projection, scalar functions); membership of a bag by flow
(`member_flow`) agrees with the brute-force set. Rule 5: UNION ALL is the concatenation of the
parts. The last loop checks that each description of the family has the exchange property.
"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
rng = random.Random(3)
DOM = [0, 1, 2, 3, None]

def where_part(part, keep):
    vis, F, lo, hi = part
    Pv = canon([x for x in vis if keep(x)]); Fn = F + len(vis) - len(Pv)
    return (Pv, 0, max(0, lo - Fn), min(hi, len(Pv)))           # plain (no hidden) output
def where_part_hidden(part, keep):
    vis, F, lo, hi = part
    Pv = canon([x for x in vis if keep(x)]); return (Pv, F + len(vis) - len(Pv), lo, hi)

def rand_pred(rng):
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
    # M-natural exchange holds for random family members (overlapping parts, hidden, one global)
    for _ in range(1500):
        parts = [rand_part(rng, 3, [0, 1, 2], maxF=2) for _ in range(rng.randint(1, 3))]
        g = [] if rng.random() < .3 else [('total', (a := rng.randint(0, 5)), a + rng.randint(0, 2))]
        D = denot(parts, g)
        assert mnat_violation(D) is None, (parts, g); cnt['Mnat family'] += 1
    print(dict(cnt))


if __name__ == "__main__":
    main()
