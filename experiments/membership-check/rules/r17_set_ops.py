"""Rule 17: INTERSECT and EXCEPT (set semantics, NULLs equal) over chosen sub-bags.

A closed formula when one side is certain, for both operand orders, and a dynamic program when
both sides choose, each against brute force. The script prints a set without a description.
"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from collections.abc import Iterator
rng = random.Random(17)
DOM = [0, 1, 2, 3, None]
def feas(T: Bag, k: int, Sset: set[Row]) -> bool:
    """Set Sset is set(c) for some k-sub-bag c of T, i.e. |S| <= k <= |T_S| and S subset of set(T)."""
    cT = Counter(T); return all(cT[v] for v in Sset) and len(Sset) <= k <= sum(cT[v] for v in Sset)
def powerset(xs: Sequence[Row]) -> Iterator[tuple[Row, ...]]:
    """Each subset of xs, as a tuple."""
    return itertools.chain.from_iterable(itertools.combinations(xs, j) for j in range(len(xs) + 1))
def one_side(T: Bag, k: int, Rset: set[Row], op: str) -> set[Bag]:
    """Closed form when the other side is the certain set Rset. op in I (c INTERSECT R), E (c EXCEPT R), I2 (R INTERSECT c), E2 (R EXCEPT c)."""
    cT = Counter(T); inR = sum(m for v, m in cT.items() if v in Rset); outR = len(T) - inR
    if op in ('I', 'I2', 'E2'):
        V = sorted({v for v in cT if v in Rset}, key=key); res = set()
        for S in powerset(V):
            if len(S) <= k <= sum(cT[v] for v in S) + outR:
                res.add(canon(S) if op != 'E2' else canon(set(Rset) - set(S)))
        return res
    W = sorted({v for v in cT if v not in Rset}, key=key)
    return {canon(D) for D in powerset(W) if len(D) <= k <= sum(cT[v] for v in D) + inR}
def dp_both(X: Iterable[Row], T1: Bag, k1: int, T2: Bag, k2: int, op: str) -> bool:
    """Whether X is an INTERSECT (op I) or EXCEPT (op E) result when both sides choose a sub-bag
    of fixed size: a dynamic program over the values."""
    c1, c2 = Counter(T1), Counter(T2); X = set(X); st = {(0, 0, 0, 0)}
    for v in set(c1) | set(c2) | X:
        if op == 'I': opts = [(1, 1)] if v in X else [(1, 0), (0, 1), (0, 0)]
        else: opts = [(1, 0)] if v in X else [(0, 0), (0, 1), (1, 1)]
        new = set()
        for a, b in opts:
            if (a and not c1[v]) or (b and not c2[v]): continue
            for na, sa, nb, sb in st:
                new.add((na + a, min(k1, sa + a * c1[v]), nb + b, min(k2, sb + b * c2[v])))
        st = new
    return any(na <= k1 <= sa and nb <= k2 <= sb for na, sa, nb, sb in st)
def main() -> None:
    """Run the checks of this script and print their counts."""
    cnt = Counter(); viol = None
    for _ in range(2500):
        T = rand_bag(rng, rng.randint(0, 6), DOM); k = rng.randint(0, len(T)); R = set(rand_bag(rng, rng.randint(0, 4), DOM))
        for op in ('I', 'E', 'I2', 'E2'):
            f = {'I': lambda c: set(c) & R, 'E': lambda c: set(c) - R, 'I2': lambda c: R & set(c), 'E2': lambda c: R - set(c)}[op]
            brute = {canon(f(c)) for c in subbags(T, k, k)}
            assert brute == one_side(T, k, R, op), (T, k, R, op); cnt['17 one side ' + op] += 1
            v = mnat_violation(brute)
            if v and op == 'I' and (viol is None or len(T) < len(viol[0])): viol = (T, k, R, sorted(brute, key=key), v)
    for _ in range(1500):
        T1 = rand_bag(rng, rng.randint(0, 5), DOM); k1 = rng.randint(0, len(T1)); T2 = rand_bag(rng, rng.randint(0, 5), DOM); k2 = rng.randint(0, len(T2))
        for op in ('I', 'E'):
            f = (lambda a, b: a & b) if op == 'I' else (lambda a, b: a - b)
            brute = {canon(f(set(a), set(b))) for a in subbags(T1, k1, k1) for b in subbags(T2, k2, k2)}
            for X in powerset(sorted(set(T1) | set(T2), key=key)):
                assert (canon(X) in brute) == dp_both(X, T1, k1, T2, k2, op), (X, T1, k1, T2, k2, op); cnt['17 both sides DP checks ' + op] += 1
    print(dict(cnt)); print("INTERSECT image not M-nat example:", viol)


if __name__ == "__main__":
    main()
