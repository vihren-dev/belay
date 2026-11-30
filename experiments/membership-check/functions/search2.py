"""Search: lists of three or four doubles whose `sum` depends on the order.

Prints up to six such lists, with their results over all orders.
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kbn import outcomes


def main() -> None:
    """Run the search and print what it found."""
    rng = random.Random(2)
    c = 0
    for t in range(300000):
        n = rng.choice([3, 4])
        vals = [rng.choice([1.0, -1.0])*rng.choice([1, 3, 7, 0.1, 0.3])*10.0**rng.randint(-20, 20) for _ in range(n)]
        o = outcomes(vals)
        if len(o) > 1:
            print(n, vals, sorted(o)); c += 1
            if c > 5: break


if __name__ == "__main__":
    main()
