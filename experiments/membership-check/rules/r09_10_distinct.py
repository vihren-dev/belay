"""Rules 9 and 10: DISTINCT with classes of rows that compare equal but differ.

Rows `x` and `y` are in one class when `x // 2 == y // 2`. Rule 9: DISTINCT over a certain bag is
one pick part for each class. Rule 10: over a chosen sub-bag of size `k`, a closed formula for one
part, and membership by flow for several parts. The script prints a set without a description.
"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
rng = random.Random(9)
def cls(x: int) -> int:
    """The class of a row: x and y compare equal but differ when x // 2 == y // 2."""
    return x // 2


def distinct_ops(c: Bag) -> set[Bag]:
    """Operational: any order, keep the first row of each class."""
    out = set()
    for p in set(itertools.permutations(c)):
        seen = set(); kept = []
        for x in p:
            if cls(x) not in seen: seen.add(cls(x)); kept.append(x)
        out.add(canon(kept))
    return out
def rule9(C: Bag) -> list[Part]:
    """Rule 9: DISTINCT over a certain bag is one pick of one row for each class."""
    return [P(sorted({x for x in C if cls(x) == k}), 1, 1) for k in sorted({cls(x) for x in C})]

def rule10_closed(T: Bag, k: int) -> set[Bag]:
    """Rule 10: the DISTINCT results over the sub-bags of size k of T: a set of classes K with
    |K| <= k <= the rows of these classes, and one member of each class of K."""
    by = defaultdict(list)
    for x in T: by[cls(x)].append(x)
    out = set()
    for K in itertools.chain.from_iterable(itertools.combinations(sorted(by), j) for j in range(len(by) + 1)):
        if len(K) <= k <= sum(len(by[c]) for c in K):
            for reps in itertools.product(*[sorted(set(by[c])) for c in K]): out.add(canon(reps))
    return out

def member_distinct_multi(r: Bag, parts: Sequence[Part]) -> bool:
    """Rule 10 over several parts: membership of r by flow, with the rows of the classes of r
    as the only visible rows."""
    if len({cls(x) for x in r}) != len(r): return False
    E = []
    for i, (T, F, lo, hi) in enumerate(parts):
        cc = Counter(cls(x) for x in T)
        for x in r:
            if x in T: E.append((('rep', cls(x)), ('pc', i, cls(x)), 0, 1))
            if cc[cls(x)]: E.append((('ext', cls(x)), ('pc', i, cls(x)), 0, None))
            if cc[cls(x)]: E.append((('pc', i, cls(x)), ('p', i), 0, cc[cls(x)]))
        if F: E.append(('S', ('p', i), 0, F))
        E.append((('p', i), 'T', lo, hi))
    for x in r: E += [('S', ('rep', cls(x)), 1, 1), ('S', ('ext', cls(x)), 0, None)]
    E.append(('T', 'S', 0, None))
    return circulation_feasible(E)

def main() -> None:
    """Run the checks of this script and print their counts."""
    cnt = Counter()
    for _ in range(1500):
        C = rand_bag(rng, rng.randint(0, 6), range(6))
        assert distinct_ops(C) == denot(rule9(C)); cnt['9'] += 1
    for _ in range(800):
        T = rand_bag(rng, rng.randint(0, 6), range(6)); k = rng.randint(0, len(T))
        brute = set().union(*[distinct_ops(c) for c in subbags(T, k, k)])
        assert brute == rule10_closed(T, k), (T, k); cnt['10 one part closed form'] += 1
    for _ in range(600):
        parts = [rand_part(rng, 3, range(6), maxF=1) for _ in range(rng.randint(1, 3))]
        brute = set()
        for c in denot(parts): brute |= distinct_ops(c)
        allv = sorted({x for p in parts for x in p[0]})
        cands = {canon(s) for j in range(len(allv) + 1) for s in itertools.combinations(allv, j)}
        for r in cands:
            assert (r in brute) == member_distinct_multi(r, parts), (r, parts); cnt['10 multi-part flow membership checks'] += 1
    print(dict(cnt))
    # M-natural counterexample (one part, all classes singletons): T = {0,0,2,4}, k = 2
    img = rule10_closed((0, 0, 2, 4), 2); print("T={0,0,2,4},k=2 image", sorted(img), "violation", mnat_violation(img))


if __name__ == "__main__":
    main()
