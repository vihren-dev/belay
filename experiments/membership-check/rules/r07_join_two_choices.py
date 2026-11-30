"""Rule 7: a join of two independent described sets.

The cross product of two choices is outside the family (exchange violations are counted).
Membership with all columns kept is decided by factoring the counts of the result. With a join
predicate, "the empty result is permitted" is the same as a biclique in the complement graph.
"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from math import gcd
rng = random.Random(7)
def cross(c1: Bag, c2: Bag) -> Bag:
    """The rows of the cross join of two bags."""
    return canon([(a, x) for a in c1 for x in c2])

def member_cross_allcols(r: Bag, S1: Sequence[Part], S2: Sequence[Part]) -> bool:
    """Membership of r in the cross join of two described sets, when r keeps all columns: search
    for two operand bags whose multiplicities multiply to the multiplicities of r (each row of an
    operand repeats once for each row of the other), and test that each is a member of its
    described set."""
    if not r: return member_flow((), S1) or member_flow((), S2)
    m = Counter(r); A = sorted({a for a, _ in r}, key=key); B = sorted({x for _, x in r}, key=key)
    if any(m[(a, x)] == 0 for a in A for x in B): return False
    x0, a0 = B[0], A[0]
    for d in range(1, min(m[(a, x0)] for a in A) + 1):
        if any(m[(a, x0)] % d for a in A): continue
        m1 = {a: m[(a, x0)] // d for a in A}
        if any(m[(a0, x)] % m1[a0] for x in B): continue
        m2 = {x: m[(a0, x)] // m1[a0] for x in B}
        if all(m[(a, x)] == m1[a] * m2[x] for a in A for x in B):
            c1 = canon([a for a in A for _ in range(m1[a])]); c2 = canon([x for x in B for _ in range(m2[x])])
            if member_flow(c1, S1) and member_flow(c2, S2): return True
    return False

def main() -> None:
    """Run the checks of this script and print their counts."""
    cnt = Counter(); smallest = None
    for _ in range(1500):
        S1 = [rand_part(rng, 3, [0, 1, 2]) for _ in range(rng.randint(1, 2))]
        S2 = [rand_part(rng, 3, ['x', 'y']) for _ in range(rng.randint(1, 2))]
        img = {cross(c1, c2) for c1 in denot(S1) for c2 in denot(S2)}
        v = mnat_violation(img)
        if v:
            sz = sum(len(p[0]) for p in S1 + S2)
            if smallest is None or sz < smallest[0]: smallest = (sz, S1, S2, sorted(img), v)
            cnt['cross image violates M-nat (not in plain family)'] += 1
        else: cnt['cross image M-nat ok'] += 1
        cand = set(img)
        for c1 in subbags(canon([x for p in S1 for x in p[0]])):
            for c2 in subbags(canon([x for p in S2 for x in p[0]])): cand.add(cross(c1, c2))
        for r in cand:
            assert (r in img) == member_cross_allcols(r, S1, S2), (r, S1, S2); cnt['allcols membership checks'] += 1
    print(dict(cnt)); print("smallest M-nat violation:", smallest)

    # With a predicate: the empty result is permitted iff the complement bipartite graph has a k1 x k2 biclique.
    for _ in range(300):
        n1, n2 = rng.randint(1, 5), rng.randint(1, 5); k1, k2 = rng.randint(0, n1), rng.randint(0, n2)
        E = {(i, j) for i in range(n1) for j in range(n2) if rng.random() < .5}
        perm = any(not any((i, j) in E for i in a for j in b)
                   for a in itertools.combinations(range(n1), k1) for b in itertools.combinations(range(n2), k2))
        via_sem = () in {canon([(i, j) for i in c1 for j in c2 if (i, j) in E])
                         for c1 in subbags(tuple(range(n1)), k1, k1) for c2 in subbags(tuple(range(n2)), k2, k2)}
        assert perm == via_sem; cnt['biclique equivalence'] += 1
    print("biclique equivalence checks", cnt['biclique equivalence'])


if __name__ == "__main__":
    main()
