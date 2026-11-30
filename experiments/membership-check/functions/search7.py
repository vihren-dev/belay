"""Search: integer inputs whose `total` (or `avg`) depends on the order.

Over integer-class inputs, an order whose running sum leaves the 64-bit range switches `SumState.add`
to the approximate sum (Kahan-Babuska-Neumaier), and another order can stay exact. `total` and
`avg` never fail, so the question is whether their value changes. `total` here follows
`SumState.totalValue` of `Summation.lean` with the helpers of `kbn.py`. The script asserts that
every order of `MAX_INT, 1, -1` gives the same `total`, then searches lists of two to four
integers. A result of 0 means that the search found none; it does not show that none exists.
"""
import itertools
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kbn import B, tmod

MAX_INT = 2 ** 63 - 1


def total(vals: list[int]) -> float:
    """The value of `total` over integer inputs in this order: the exact sum as a double while it
    fits in 64 bits, else the approximate sum from the point at which it left the range."""
    isum, approx, s, e = 0, False, 0.0, 0.0

    def add_double(v: float) -> None:
        """One Kahan-Babuska-Neumaier step."""
        nonlocal s, e
        t = s + v
        e += ((s - t) + v) if abs(s) > abs(v) else ((v - t) + s)
        s = t

    def add_int(v: int) -> None:
        """Add an integer to the approximate sum, in two parts when it is large."""
        if v <= -B or v >= B:
            small = tmod(v, 16384); add_double(float(v - small)); add_double(float(small))
        else: add_double(float(v))

    for x in vals:
        if approx: add_int(x)
        elif -2 ** 63 <= isum + x < 2 ** 63: isum += x
        else:
            approx = True
            if isum <= -B or isum >= B:
                small = tmod(isum, 16384); s, e = float(isum - small), float(small)
            else: s, e = float(isum), 0.0
            add_int(x)
    if not approx: return float(isum)
    return s if (math.isinf(e) or math.isnan(e)) else s + e


def main() -> None:
    """Check the example, then search random lists and print the number found."""
    example = {total(list(p)) for p in itertools.permutations([MAX_INT, 1, -1])}
    assert example == {2.0 ** 63}, example
    print("MAX_INT, 1, -1: one total", sorted(example))
    rng = random.Random(7); found = 0; overflowing = 0
    for _ in range(100000):
        vals = []
        for _ in range(rng.choice([2, 3, 4])):
            r = rng.random()
            if r < 0.4: vals.append(rng.randrange(2 ** 62, 2 ** 63))
            elif r < 0.6: vals.append(-rng.randrange(2 ** 62, 2 ** 63 + 1))
            elif r < 0.8: vals.append(rng.randrange(-2 ** 54, 2 ** 54))
            else: vals.append(rng.randrange(-20000, 20000))
        prefix_out = any(not (-2 ** 63 <= sum(p[:i]) < 2 ** 63) for p in itertools.permutations(vals) for i in range(1, len(vals) + 1))
        overflowing += prefix_out
        if len({total(list(p)) for p in itertools.permutations(vals)}) > 1:
            print(vals); found += 1
    print("lists with an order that overflows:", overflowing, "found:", found)


if __name__ == "__main__":
    main()
