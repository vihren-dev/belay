"""Search: orders of a long list of 64-bit integers that give different values of `total`.

`search8.py` tries lists of at most 200 integers. The reasoning that each order gives the double
nearest to the exact sum holds only while the error term of the sum stays below 2^53. This script
tries five lists of 4.7 to 8.4 million integers: some copies of the largest integer, the same
number of copies of its negation, and random odd integers of a given width. It computes `total`
(`search7.total`) in three orders: the large values around the small ones, the large values
cancelled in pairs first, and the small values first. For each list it prints the number of large
pairs, the number of small values, their width in bits, and the two differences of the totals. A
difference of 0.0 does not show that no order of the list gives a different total.
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from search7 import MAX_INT, total

SHAPES: list[tuple[int, int, int]] = [
    (2**20, 2**22, 31), (2**18, 2**22, 40), (2**10, 2**23, 62), (2**21, 2**22, 33), (4, 2**23, 62)]


def main() -> None:
    """Compare `total` over three orders of the list of each shape of `SHAPES`.

    A difference that is not 0.0 shows that `total` reads the order for a list longer than the
    lists of `search8.py`. Print one line for each shape.
    """
    rng = random.Random(7)
    for pairs, count, bits in SHAPES:
        small = [rng.randrange(1, 2**bits) | 1 for _ in range(count)]
        around = total([MAX_INT] * pairs + small + [-MAX_INT] * pairs)
        cancelled = total([MAX_INT, -MAX_INT] * pairs + small)
        small_first = total(small + [MAX_INT] * pairs + [-MAX_INT] * pairs)
        print(pairs, count, bits, around - cancelled, small_first - cancelled, flush=True)


if __name__ == "__main__":
    main()
