"""Search: lists of 64-bit integers whose `total` is not the correctly rounded exact sum.

`total` over integers stays exact while the running sum fits in 64 bits, and continues as a
Kahan-Babuska-Neumaier sum after an overflow (`search7.total`). If each order gives the double
nearest to the exact sum, `total` and `avg` over integers do not depend on the order. The script
tries lists of 2 to 200 integers near the limits of the two-part split (2^52, multiples of 16384,
the ends of the 64-bit range): all orders of a list of at most five values, else 40 random orders.
It prints the number of lists, the number of orders with an overflow, and the number of lists with
a total that differs from the nearest double. A result of 0 does not show that no such list exists.
"""
import itertools
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from search7 import MAX_INT, total

MIN_INT = -2**63
def pool(rng: random.Random) -> int:
    """One integer of the 64-bit range, with more weight on the limits of the split."""
    k = rng.randrange(8)
    if k == 0: return rng.choice([MAX_INT, MIN_INT, MAX_INT-1, MIN_INT+1])
    if k == 1: return rng.choice([1,-1]) * (2**rng.randrange(50, 63) + rng.randrange(-3, 4))
    if k == 2: return rng.choice([1,-1]) * rng.randrange(2**52-5, 2**52+5)
    if k == 3: return rng.choice([1,-1]) * (rng.randrange(1, 2**49) * 16384 + rng.choice([0, 1, 8191, 8192, 8193, 16383]))
    if k == 4: return rng.randrange(-20, 20)
    return rng.randrange(MIN_INT, MAX_INT + 1)

def main() -> None:
    """Run the search and print the three counts."""
    rng = random.Random(11); bad = 0; over = 0; lists = 0
    for trial in range(60000):
        n = rng.choice([2,3,4,5,6,8,12,30,200])
        vals = [pool(rng) for _ in range(n)]
        exact = sum(vals); want = float(exact)  # Python rounds an int correctly to the nearest double
        orders = itertools.permutations(vals) if n <= 5 else (rng.sample(vals, n) for _ in range(40))
        seen = set()
        for p in orders:
            p = list(p); run = 0; o = False
            for x in p:
                run += x
                if not -2**63 <= run < 2**63: o = True; break
            over += o
            seen.add(total(p))
        lists += 1
        if seen != {want}:
            bad += 1
            if bad < 5: print('DIFF', vals, seen, want)
    print('lists', lists, 'orders with overflow', over, 'lists with a wrong or order-dependent total', bad)


if __name__ == "__main__":
    main()
