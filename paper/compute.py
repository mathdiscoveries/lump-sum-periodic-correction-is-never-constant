"""Replay the path in the illustration and check the split and phase estimates exactly."""

# Standard Library
from fractions import Fraction
from itertools import accumulate, product
from math import comb

# First Party
from ouropen_emit import Emitter


def main():
    out = Emitter()
    u = Fraction(2)
    path = list(accumulate((1, -1, -1), initial=0))
    out.check('walk_endpoint', path == [0, 1, 0, -1])
    # At zero driving coordinates every step is up. The geometric
    # sum for each half is 1/(1-1/u), with the second shifted by one.
    half = 1 / (1 - 1 / u)
    out.check('limit_at_zero_drives', half + half / u == 3)
    for n in range(1, 9):
        surviving = 0
        for steps in product((-1, 1), repeat=n - 1):
            path = list(accumulate(steps, initial=0))
            bottom = min(path)
            cut = path.index(bottom)
            left = sum(u**(bottom - x) for x in path[:cut])
            right = sum(u**(bottom - x) for x in path[cut:])
            total = sum(u**(-x) for x in path)
            assert total == (left + right) * u**(-bottom)
            assert (total < n) == (left + right < n * u**bottom)
            surviving += bottom == 0
        out.check(f'survival_{n}', surviving == comb(n - 1, (n - 1) // 2))
    path = list(accumulate((1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1), initial=0))
    out.emit('depth', -min(path), note='Depth of the illustrated walk')
    # The lower bound is positive if the fourth root exceeds 1 + test.
    endpoint = Fraction(23, 2)
    test = 8 * endpoint / (endpoint - 1)**2
    out.check('positive_at_endpoint', (1 + test)**4 < endpoint)
    out.emit('root_test', test, note='Fourth-root test at the left endpoint')
    base = Fraction(16)
    root = Fraction(2)
    out.check('fourth_root', root**4 == base)
    gap = Fraction(1, 4) - 2 * base / ((base - 1)**2 * (root - 1))
    mean = 2 * base * (base + 1) / (base - 1)**2
    lower = gap - mean / (root * (base - 1))
    out.check('positive_quarter', lower > 0)
    out.emit('phase_gap', gap, note='Quarter-phase gap bound at base 16')
    out.emit('quarter_lower', lower, note='Quarter-phase value bound at base 16')
    out.save()


if __name__ == '__main__':
    main()
