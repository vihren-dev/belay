"""Search: two doubles, then an integer below 2^52 with a double, whose `sum` depends on the order.

Prints each pair found and the number found. A result of 0 means that the search found none; it
does not show that none exists.
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kbn import outcomes


def main() -> None:
    """Run the search and print what it found."""
    rng = random.Random(5)
    c = 0
    for t in range(1000000):
        r = lambda: rng.choice([1.0, -1.0])*rng.random()*10.0**rng.randint(-30, 300)
        vals = [r(), r()]
        if len(outcomes(vals)) > 1: print(vals, sorted(outcomes(vals))); c += 1
        if c > 3: break
    # ints below 2^52 with a real
    for t in range(1000000):
        vals = [rng.choice([1, -1])*rng.randint(0, 2**52-1), rng.choice([1.0, -1.0])*rng.random()*10.0**rng.randint(-30, 30)]
        if len(outcomes(vals)) > 1: print("small int", vals, sorted(outcomes(vals))); c += 1; break
    print("done", c)


if __name__ == "__main__":
    main()
