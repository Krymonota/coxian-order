"""Expand the extra polynomial directly, keeping powers of theta through three."""

from fractions import Fraction


def multiply(rows, shift):
    """Multiply by z + shift(theta). Row j holds the polynomial at z^j."""
    out = [[0] * 4 for _ in range(len(rows) + 1)]
    for j, row in enumerate(rows):
        for k, coefficient in enumerate(row):
            out[j + 1][k] += coefficient
            for r, term in enumerate(shift[: 4 - k]):
                out[j][k + r] += coefficient * term
    return out


def quotient(m):
    """Compute E_*/Q_0 without using the partial fractions in the proof."""
    t = m - m % 2
    ell = t - 4
    first = t - 2
    beta = 4 * (first + 1 - Fraction(5, 8) - 4 * ell)
    omega = Fraction(3, 2**first)
    shifts = [[1, -1], [1, 2], [1, 2, beta], [Fraction(1, 2), 0, 0, omega]]
    rows = [[1, 0, 0, 0]]
    for shift in shifts + [[Fraction(3, 4)]] * ell:
        rows = multiply(rows, shift)

    # Twice the denominator is 1 + 4z + 5z^2 + 2z^3.
    result = []
    for j, row in enumerate(rows):
        coefficient = [2 * term for term in row]
        for offset, factor in enumerate((4, 5, 2), start=1):
            if offset <= j:
                for k, term in enumerate(result[j - offset]):
                    coefficient[k] -= factor * term
        result.append(coefficient)
    return result


def check_coefficients():
    for m in range(4, 61):
        expansion = quotient(m)
        assert len(expansion) >= m
        assert all(row[0] > 0 for row in expansion[:-3])
        scale = 4 * Fraction(1, 4) ** (m - m % 2 - 4)
        for row, numerator in zip(expansion[-3:], (1, 1, 3), strict=True):
            assert row == [0, 0, 0, scale * Fraction(numerator, 8)]
    print("Old sizes 4 to 60: the three normalized coefficients are 1/8, 1/8, 3/8.")
