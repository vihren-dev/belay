"""Search: lists of three doubles whose `sum` depends on the order and stays finite.

Prints up to four such lists and the number found.
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kbn import outcomes


def main() -> None:
    """Run the search and print what it found."""
    rng = random.Random(3)
    c = 0
    for t in range(2000000):
        vals = [rng.choice([1.0, -1.0])*rng.choice([1, 3, 7, 0.1, 0.3, 0.7, 1.1])*10.0**rng.randint(-20, 20) for _ in range(3)]
        o = outcomes(vals)
        if len(o) > 1 and all("inf" not in x for x in o):
            print(vals, sorted(o)); c += 1
            if c > 3: break
    print("done", c)


if __name__ == "__main__":
    main()
