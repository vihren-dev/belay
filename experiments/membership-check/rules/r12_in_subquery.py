"""Rule 12: `u.x IN (q)` and `NOT IN (q)` when `q` chooses a sub-bag of size `k`.

SQL three-valued logic with NULLs, with plain equality and with classes. The closed formula
names the sets of matched classes that a choice can give; it is checked against brute force.
"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from collections.abc import Callable, Iterator
rng = random.Random(12)
def in3(v: Row, c: Bag, cls: Callable[[Row], Row]) -> bool | None:
    """`v IN c` with SQL three-valued logic, with equality of classes."""
    if not c: return False
    if v is None: return None
    if any(x is not None and cls(x) == cls(v) for x in c): return True
    return None if any(x is None for x in c) else False
def not3(b: bool | None) -> bool | None:
    """NOT with SQL three-valued logic."""
    return None if b is None else (not b)
def brute(U: Bag, T: Bag, k: int, neg: bool, cls: Callable[[Row], Row]) -> set[Bag]:
    """The outer rows U that pass `IN` (or `NOT IN` when neg) over each k-sub-bag of T."""
    out = set()
    for c in subbags(T, k, k):
        out.add(canon([u for u in U if (not3(in3(u, c, cls)) if neg else in3(u, c, cls)) is True]))
    return out
def feasible_S(T: Bag, k: int, V: set[Row], cls: Callable[[Row], Row]) -> Iterator[set[Row]]:
    """All S subset of V (classes) with |S| <= k <= |T_S| + |T_other|, T_other = rows whose class not in V (NULL included)."""
    other = sum(1 for x in T if x is None or cls(x) not in V)
    sz = Counter(cls(x) for x in T if x is not None and cls(x) in V)
    Vs = sorted(sz)
    for j in range(len(Vs) + 1):
        for S in itertools.combinations(Vs, j):
            if len(S) <= k <= sum(sz[s] for s in S) + other: yield set(S)
def closed(U: Bag, T: Bag, k: int, neg: bool, cls: Callable[[Row], Row]) -> set[Bag]:
    """The closed formula of rule 12: the outer rows that pass for each feasible set of matched
    classes."""
    V = {cls(u) for u in U if u is not None}
    if not neg:
        return {canon([u for u in U if u is not None and cls(u) in S]) for S in feasible_S(T, k, V, cls)}
    if k == 0: return {canon(U)}
    out = set()
    if any(x is None for x in T): out.add(())
    Tn = [x for x in T if x is not None]
    if k <= len(Tn):
        out |= {canon([u for u in U if u is not None and cls(u) not in S]) for S in feasible_S(Tn, k, V, cls)}
    return out
def main() -> None:
    """Run the checks of this script and print their counts."""
    cnt = Counter()
    for name, cls in (('plain', lambda x: x), ('classes x//2', lambda x: x // 2)):
        for nulls in (False, True):
            dom = [0, 1, 2, 3, 4] + ([None] if nulls else [])
            for _ in range(1000):
                T = rand_bag(rng, rng.randint(0, 6), dom); U = rand_bag(rng, rng.randint(0, 5), dom); k = rng.randint(0, len(T))
                for neg in (False, True):
                    assert brute(U, T, k, neg, cls) == closed(U, T, k, neg, cls), (name, U, T, k, neg)
                    cnt[f"{name} nulls={nulls} {'NOT IN' if neg else 'IN'}"] += 1
    print(dict(cnt))


if __name__ == "__main__":
    main()
