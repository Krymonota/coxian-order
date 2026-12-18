"""Exact interval checks for the five-state example.

Intervals are closed. All endpoints are rational, including ones entered as
decimal strings. The displayed decimal enclosures in the paper are tested
by strict rational comparisons.
"""

from fractions import Fraction

from intervals import Interval, bisect_root
from matrices import det_at

T = (
    (-8, 1, 0, 7, 0),
    (0, -6, 1, 0, 0),
    (9, 0, -11, 2, 0),
    (0, 0, 0, -1, 1),
    (2, 0, 0, 0, -2),
)
CHARACTERISTIC = (1, 28, 279, 1161, 1723, 110)
BAD_BLOCK = (1, 25, 202, 519)


def value(coefficients, z):
    result = 0
    for coefficient in coefficients:
        result = z * result + coefficient
    return result


def minor(matrix, i):
    return tuple(row[:i] + row[i + 1 :] for row in matrix[:i] + matrix[i + 1 :])


def numerator(z):
    # The second diagonal cofactor, after removing the exit rate 5.
    return (z + 11) * value((1, 11, 26, 2), z)


def check_polynomials():
    # Degree at most five, so six evaluations prove each polynomial identity.
    assert [-sum(row) for row in T] == [0, 5, 0, 0, 0]
    for z in range(6):
        assert det_at(T, z) == value(CHARACTERISTIC, z)
        assert det_at(minor(T, 1), z) == numerator(z)
        assert det_at(tuple(row[:3] for row in T[:3]), z) == value(BAD_BLOCK, z)
    _, b, c, d = BAD_BLOCK
    assert b * b * c * c - 4 * c**3 - 4 * b**3 * d - 27 * d * d + 18 * b * c * d == -279


def isolate(hundredths):
    """Refine a sign-changing bracket for a rate, the negative of a root."""
    lo, hi = Fraction(hundredths, 100), Fraction(hundredths + 1, 100)
    return bisect_root(lambda x: value(CHARACTERISTIC, -x), lo, hi, steps=32)


def tests(rates):
    # Divide all columns by 5. The initial column is then the second unit vector.
    column = [Interval.point(i == 1) for i in range(len(T))]
    result = [column]
    for rate in rates[:-1]:
        column = [
            sum(a * q for a, q in zip(row, column, strict=True)) + rate * column[i]
            for i, row in enumerate(T)
        ]
        result.append(column)
    return list(zip(*result, strict=True))


def check_five():
    check_polynomials()
    rates = [isolate(k) for k in (986, 952, 511, 342, 6)]
    for rate in rates:
        assert numerator(-1 * rate).sign() != "0"

    expected = [
        ["0++-+", "+++-+", "00+-+", "000++", "00+++"],
        ["0+++++", "++++-+", "00++++", "000+++", "00++++"],
        ["0++++++", "+++++++", "00+++++", "000++++", "00+++++"],
    ]
    for count, pattern in enumerate(expected):
        rows = tests(rates[:2] + [Interval.point(6)] * count + rates[2:])
        assert ["".join(entry.sign() for entry in row) for row in rows] == pattern

    q = tests(rates)[1]
    assert q[3].inside("-3.04", "-3.03")
    assert q[4].inside("3.41", "3.42")
    # Any useful single extra rate must exceed the third rate, hence exceeds 5.
    assert (q[4] + (5 + (-1) * rates[3]) * q[3]).sign() == "-"
    print("Five states: all poles visible from state 2, CA-I fails, minimum 7.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the assertions are active.")
    check_five()
