"""Reproduce the seven-state example in Appendix B.

All coordinates and column numbers start at zero. Run this file separately
to print the transient generator and its exit column as rational numbers.
"""

from fractions import Fraction as F
from itertools import pairwise
from math import prod

from intervals import Interval, bisect_root
from matrices import apply, columns, det_at, determinant

DELTA = F(1, 200)
THETA = F(1, 100)
TAU = DELTA**5
A = TAU / 4
C = F(1, 2)
B = F(49, 100)
STATES = range(7)
HEAD_COST = (4, 3, 3, 0, 0, 0, 0)
OLD_COST = (0, 0, 0, 2, 1, 0, 0)


def attachment(d):
    return (
        (-C, 0, A, 0, 0, 0, 0),
        (1, -1, 0, 0, 0, 0, d**2 / 3),
        (0, 1, -1, 0, 0, 0, 0),
        (0, 0, 1, -13 * d, d, 0, 0),
        (0, 0, 0, d, -13 * d, d / 100, d),
        (0, 0, 0, 0, d, -d, 0),
        (0, 0, 0, 0, 0, 3 * d, -3 * d),
    )


H = attachment(DELTA)


def cubic(z):
    return (z + 1) * (z + 1) * (z + C) - A


def slow(z):
    w = z * 200 + 3
    return DELTA**4 * (
        w * (w - 2) * ((w + 10) * (w + 10) - 1) - (3 + F(1, 100) * w) * (w + 10)
    )


def characteristic(z):
    return cubic(z) * slow(z) - TAU * (z + C)


def numerators(z):
    w = z * 200 + 3
    r = slow(z)
    return (
        (z + 1) * (z + 1) * r - TAU,
        (z + 1) * r,
        r,
        DELTA**3 * (w * (w - 2) * (w + 10) - (3 + F(1, 100) * w)),
        DELTA**3 * w * (w - 2),
        DELTA**3 * w,
        3 * DELTA**3,
    )


def generator():
    # The determinant and its cofactors have degree at most seven.
    for z in range(8):
        assert det_at(H, z) == characteristic(z)
        matrix = [tuple(z * (i == j) - H[i][j] for j in STATES) for i in STATES]
        for i, value in enumerate(numerators(z)):
            minor = [row[:i] + row[i + 1 :] for row in matrix[1:]]
            assert (-1) ** i * determinant(minor) == value
    h = [v / characteristic(0) for v in numerators(0)]
    assert min(h) > 0
    t = [[H[i][j] * h[j] / h[i] for j in STATES] for i in STATES]
    assert all(t[i][j] >= 0 for i in STATES for j in STATES if i != j)
    assert all(-sum(t[i]) == (i == 0) / h[i] for i in STATES)
    assert min(t[i][i - 1] for i in range(1, 7)) > 0
    assert min(t[0][2], t[1][6]) > 0
    return t


def poles():
    brackets = [(F(-9, 8), -1), (-1, F(-7, 8)), (F(-5, 8), F(-3, 8))]
    for left in (-14, -12, -4, -1):
        brackets.append((DELTA * left, DELTA * (left + 1)))
    roots = [bisect_root(characteristic, a, b, steps=160) for a, b in brackets]
    assert all(x.hi < y.lo for x, y in pairwise(roots))
    assert roots[-1].hi < 0
    assert cubic(roots[1]).hi < 0 < cubic(roots[2]).lo
    assert roots[2].hi < -B < roots[3].lo
    for z in roots:
        for value in numerators(z)[:-1]:
            assert value.sign() != "0"
    assert numerators(0)[-1] > 0
    return roots


def lower_bounds(roots):
    # The first three true nodes give P. Check the three coefficients with
    # the extra polynomial (z+b)^j (z+1+6a). Its factors need no sorting.
    v = [Interval.point(i == 0) for i in STATES]
    for node in roots[:3]:
        v = apply(H, node, v)
    for _ in range(3):
        assert apply(H, -1 - 6 * A, v)[1].hi < -F(1, 10**24)
        v = apply(H, -B, v)

    # Clear all positive denominators in the two-pole tests for states 3 and 4.
    u, v = roots[-2:]
    cut = -10 * DELTA
    assert roots[4].hi < cut < u.lo

    def product(x, i):
        return (
            numerators(x)[i] * prod([x + B] * 4) * prod([x - cut] * (OLD_COST[i] - 1))
        )

    for i in (3, 4):
        assert numerators(u)[i].lo > 0 and numerators(v)[i].lo > 0
        assert product(u, i).lo > F(51, 50) * product(v, i).hi > 0


def upper_bounds(roots):
    theta = THETA
    shared = [-1 + theta, -1 - 2 * theta]
    head = {
        0: [],
        3: shared + [-1 - 2 * theta - 14 * theta**2],
        4: shared + [-1 - 2 * theta - F(19, 2) * theta**2, -C - F(3, 4) * theta**3],
    }
    old = {0: [], 1: [-F(121, 10) * DELTA]}
    old[2] = [-14 * DELTA, *old[1]]

    def tests(extras):
        nodes = roots + [Interval.point(x) for x in extras]
        assert all(x.hi < roots[-1].lo for x in nodes[7:])
        return list(columns(H, nodes))

    catalog = {(g, k): tests(head[g] + old[k]) for g in head for k in old}
    for mask in range(1, 128):
        rows = [i for i in STATES if mask & (1 << i)]
        g, k = max(HEAD_COST[i] for i in rows), max(OLD_COST[i] for i in rows)
        table = catalog[g, k]
        assert len(table) == 7 + g + k
        for j, v in enumerate(table):
            for i in rows:
                assert v[i].sign() == ("+" if j >= i else "0")

    def negative_columns(table, first):
        return [
            r for r, v in enumerate(table) if any(x.sign() == "-" for x in v[first:])
        ]

    # Any nonnegative row failing the first list must pass the second.
    for g, j, first, bad in [(4, 9, 0, [5, 7]), (3, 8, 1, [4, 6])]:
        left = catalog[g, 0]
        right = tests([-1] * (g - 2) + old[2])

        assert len(left) == len(right) == 7 + g
        assert negative_columns(left, first) == [j]
        assert negative_columns(right, first) == bad
        for r in bad:
            for i in range(first, 7):
                assert left[j][i].lo + right[r][i].lo / 50 > F(1, 10**24)


def check_seven():
    generator()
    roots = poles()
    lower_bounds(roots)
    upper_bounds(roots)
    print(
        "Seven states: all seven poles visible from every state, 127 supports, four separating tests."
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the assertions are active.")
    print("state", *[f"T{i}" for i in STATES], "exit", sep="\t")
    for i, row in enumerate(generator()):
        print(i, *row, -sum(row), sep="\t")
