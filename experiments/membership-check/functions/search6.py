"""Search: two or three integers below 2^52 with one double, whose `sum` depends on the order.

Prints each list found and the number found. A result of 0 means that the search found none; it
does not show that none exists.
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kbn import outcomes


def main() -> None:
    """Run the search and print what it found."""
    rng = random.Random(6)
    c = 0
    for t in range(300000):
        vals = [rng.choice([1, -1])*(rng.randint(0, 2**52-1) >> rng.randint(0, 50)) for _ in range(rng.choice([2, 3]))]+[rng.choice([1.0, -1.0])*rng.random()*10.0**rng.randint(-20, 17)]
        o = outcomes(vals)
        if len(o) > 1: print(vals, sorted(o)); c += 1
        if c > 2: break
    print("done", c)


if __name__ == "__main__":
    main()
