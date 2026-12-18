"""Verify the three explicit starting matrices and every suffix list in Appendix A."""

from fractions import Fraction
from itertools import pairwise
from math import prod

from intervals import bisect_root
from matrices import columns, det_at

D = 1000
H = Fraction(1, D**2)
# In the variable w = z + d the path poles are inside these disjoint brackets.
BRACKETS = {
    2: (-2, 0, 2),
    3: (-2, -1, 1, 2),
    4: (-2, -1, 0, 1, 2),
}


def matrix(ell):
    size = ell + 2
    a = [[0] * size for _ in range(size)]
    for i in range(ell):
        a[i][i] = -D
        if i:
            a[i][i - 1] = a[i - 1][i] = 1
    a[ell - 1][ell] = H
    a[ell - 1][ell + 1] = a[ell][ell - 1] = 1
    a[ell][ell] = 2
    a[ell + 1][ell] = 3
    return a


def path(ell, z):
    """Leading principal determinant of zI - J."""
    previous, current = 0, 1
    for _ in range(ell):
        previous, current = current, (z + D) * current - previous
    return current


def characteristic(ell, z):
    return z * (z - 2) * path(ell, z) - (3 + H * z) * path(ell - 1, z)


def poles(ell, polynomial):
    ends = BRACKETS[ell]
    return [bisect_root(polynomial, a - D, b - D, steps=128) for a, b in pairwise(ends)]


def verify_seed(ell):
    a = matrix(ell)
    n = len(a)

    def determinant(z):
        return characteristic(ell, z)

    for z in range(n + 1):
        assert det_at(a, z) == determinant(z)

    beta = poles(ell, lambda z: path(ell, z))
    low = poles(ell, determinant)
    for r, reference in zip(low, beta, strict=True):
        assert (r - reference).inside(0, Fraction(1, 300000))
    u, v = [bisect_root(determinant, left, left + 1, steps=128) for left in (-1, 2)]
    roots = low + [u, v]
    assert all(r.hi < 3 and (3 + H * r).lo > 0 for r in roots)

    # Clear the positive denominators in the strict two-pole comparison.
    bound = -D + 3
    left = (3 + H * u) * path(ell, v) * prod([u - bound] * (ell - 1))
    right = (3 + H * v) * path(ell, u) * prod([v - bound] * (ell - 1))
    assert left.lo > right.hi > 0

    for j, q in enumerate(columns(a, roots)):
        if j <= 1 + n % 2:
            assert all(x.lo > 0 for x in q[: j + 1])

    positive = zeros = 0
    for start in range(n):
        if start < 2:
            extra = beta[:-1] + [beta[-1] - Fraction(1, 10)]
        else:
            extra = beta[: n - 1 - start]
        assert n + len(extra) == min(2 * n - 2, 2 * n - 1 - start)
        for j, q in enumerate(columns(a, roots + extra)):
            for i in range(start, n):
                if i > j:
                    assert q[i].sign() == "0"
                    zeros += 1
                else:
                    assert q[i].sign() == "+"
                    positive += 1
    print(f"Size {n}: {positive} positive tests and {zeros} structural zeros.")


def check_seeds():
    for ell in BRACKETS:
        verify_seed(ell)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the assertions are active.")
    check_seeds()
