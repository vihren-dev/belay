"""Search: two values, integers or doubles, whose `sum` depends on the order.

Prints up to four such pairs and the number found. The pairs found have an integer of magnitude
at least 2^52.
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kbn import outcomes


def main() -> None:
    """Run the search and print what it found."""
    rng = random.Random(4)
    c = 0
    for t in range(1000000):
        def r() -> int | float:
            """A random integer or double of a random magnitude."""
            k = rng.random()
            if k < 0.4: return rng.choice([1, -1])*rng.randint(0, 2**63-1) >> rng.randint(0, 62)
            return rng.choice([1.0, -1.0])*rng.random()*10.0**rng.randint(-30, 300)
        vals = [r(), r()]
        o = outcomes(vals)
        if len(o) > 1: print(vals, sorted(o)); c += 1
        if c > 3: break
    print("done", c)


if __name__ == "__main__":
    main()
