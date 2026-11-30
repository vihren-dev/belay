"""Rules 1 and 2: a window over a certain bag gives an exact description.

Rule 1: `LIMIT k OFFSET o` without `ORDER BY` is one part. Rule 2: `ORDER BY key LIMIT k OFFSET o`
is one certain part for each whole tie group in the window and one part for each cut group, with
at most two cut groups. Each check compares the description with the set of windows over all
orders of the rows that the sort permits.
"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
rng = random.Random(1)

def rule1(C: Bag, k: int, o: int) -> list[Part]:
    """Rule 1: LIMIT k OFFSET o without ORDER BY over a certain bag is one part of fixed size."""
    m = min(k, max(0, len(C) - o)); return [P(C, m, m)]

def rule2(C: Bag, k: int, o: int) -> list[Part]:
    """Rule 2: ORDER BY key LIMIT k OFFSET o over a certain bag of rows (key, payload): the
    whole tie groups inside the window [o, o+k), and a part of fixed size for each cut group."""
    s = sorted(C, key=lambda r: (key(r[0]),)) ; s = sorted(C, key=lambda r: r[0])
    parts, pos = [], 0
    keys = sorted(set(r[0] for r in C))
    for kk in keys:
        G = [r for r in C if r[0] == kk]; a, b = pos, pos + len(G); pos = b
        ov = max(0, min(b, o + k) - max(a, o))
        if ov == len(G): parts.append(certain(G))
        elif ov > 0: parts.append(P(G, ov, ov))
    return parts

def main() -> None:
    """Run the checks of this script and print their counts."""
    n1 = n2 = 0
    for _ in range(3000):
        C = rand_bag(rng, rng.randint(0, 6), [0, 1, 2]); k = rng.randint(0, 7); o = rng.randint(0, 7)
        brute = {canon(p[o:o + k]) for p in set(itertools.permutations(C))}
        assert brute == denot(rule1(C, k, o)), (C, k, o); n1 += 1
    for _ in range(3000):
        C = canon([(rng.randint(0, 2), rng.randint(0, 1)) for _ in range(rng.randint(0, 6))])
        k = rng.randint(0, 7); o = rng.randint(0, 7)
        brute = set()
        for p in set(itertools.permutations(C)):
            if all(p[i][0] <= p[i + 1][0] for i in range(len(p) - 1)): brute.add(canon(p[o:o + k]))
        out = rule2(C, k, o)
        assert brute == denot(out), (C, k, o, brute, out)
        assert sum(1 for p in out if p[2] < len(p[0])) <= 2; n2 += 1
    print("rule1 ok", n1, "rule2 ok", n2)


if __name__ == "__main__":
    main()
