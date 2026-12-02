"""SQLite's `sum` and its order: a port of `sumStep` and `sumFinalize` (3.51.0), and a search.

`run` follows the model's `Summation.lean`: an exact integer sum while every input is an
integer and the sum fits in 64 bits, then a Kahan-Babuska-Neumaier sum of doubles; an integer
overflow that no later double input clears gives `'overflow'`. `outcomes` gives the results of
all orders of the inputs. The search prints input lists whose result depends on the order:
first three doubles, then two integers and one double.
"""
import itertools
import math
import random

B = 2 ** 52


def tmod(v: int, m: int) -> int:
    """The remainder of `v` by `m` with the sign of `v`, as C's `%`."""
    r = abs(v) % m
    return r if v >= 0 else -r


def run(vals: list[int | float]) -> int | float | str:
    """The value of `sum` over the inputs in this order, or `'overflow'`."""
    st = dict(count=0, isum=0, approx=False, ovf=False, s=0.0, e=0.0)

    def addD(v: float) -> None:
        """Add a double with its error term (kahanBabuskaNeumaierStep)."""
        t = st['s'] + v
        if abs(st['s']) > abs(v): st['e'] += (st['s'] - t) + v
        else: st['e'] += (v - t) + st['s']
        st['s'] = t

    def addI(v: int) -> None:
        """Add an integer to the approximate sum, in two parts when it is large."""
        if v <= -B or v >= B:
            sm = tmod(v, 16384); addD(float(v - sm)); addD(float(sm))
        else: addD(float(v))

    def start() -> None:
        """Start the approximate sum from the exact integer sum."""
        v = st['isum']; st['approx'] = True
        if v <= -B or v >= B:
            sm = tmod(v, 16384); st['s'] = float(v - sm); st['e'] = float(sm)
        else: st['s'] = float(v); st['e'] = 0.0

    for x in vals:
        st['count'] += 1
        if isinstance(x, int):
            if not st['approx']:
                if -2 ** 63 <= st['isum'] + x < 2 ** 63: st['isum'] += x
                else: start(); st['ovf'] = True; addI(x)
            else: addI(x)
        else:
            if not st['approx']: start(); addD(x)
            else: st['ovf'] = False; addD(x)
    if not st['approx']: return st['isum']
    if st['ovf']: return 'overflow'
    e = st['e']; s = st['s']
    return s if (math.isinf(e) or math.isnan(e)) else s + e


def outcomes(vals: list[int | float]) -> set[int | float | str]:
    """The set of results of `run` over all orders of the inputs."""
    return {repr(run(list(p))) for p in itertools.permutations(vals)}


def main() -> None:
    """Print up to seven lists of three doubles, and one mixed list, whose sum depends on the order."""
    rng = random.Random(1)
    found = 0
    for trial in range(200000):
        n = 3
        vals = [rng.choice([1e16, 1.0, -1e16, 0.1, 0.2, 0.3, 1e-16, 3.0, 2**53*1.0, 1e308, -1e308, 0.5, 1e100, -1e100, 7e-17, 1.0000000000000002])*rng.choice([1, -1]) for _ in range(n)]
        o = outcomes(vals)
        if len(o) > 1:
            print(vals, sorted(o)); found += 1
            if found > 6: break
    # mixed int/real
    for trial in range(200000):
        vals = [rng.choice([2**53, 2**53+1, 2**62, 3, 1, -1, 2**63-1, -(2**63)])*rng.choice([1, -1]) for _ in range(2)]+[rng.choice([0.5, 1.0, 0.1, 1e16, -0.5, 1.5])]
        vals = [v if not isinstance(v, int) or -2**63 <= v < 2**63 else 2**63-1 for v in vals]
        o = outcomes(vals)
        if len(o) > 1 and 'overflow' not in str(o):
            print('mixed', vals, sorted(o)); break


if __name__ == "__main__":
    main()
