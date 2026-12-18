"""Closed intervals with rational endpoints for the matrix calculations."""

from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class Interval:
    lo: Fraction
    hi: Fraction

    @classmethod
    def point(cls, x):
        return cls(Fraction(x), Fraction(x))

    def __add__(self, other):
        if not isinstance(other, Interval):
            other = Interval.point(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if not isinstance(other, Interval):
            other = Interval.point(other)
        products = [x * y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Interval(min(products), max(products))

    __rmul__ = __mul__

    def sign(self):
        if self.lo > 0:
            return "+"
        if self.hi < 0:
            return "-"
        if self.lo == self.hi == 0:
            return "0"
        raise ArithmeticError(f"Sign unresolved on {self}")

    def inside(self, lo, hi):
        return Fraction(lo) < self.lo <= self.hi < Fraction(hi)


def bisect_root(polynomial, lo, hi, *, steps):
    """The caller supplies disjoint brackets accounting for the full degree."""
    lo, hi = Fraction(lo), Fraction(hi)
    assert lo < hi
    sign_at_lo = polynomial(lo)
    assert sign_at_lo * polynomial(hi) < 0
    for _ in range(steps):
        mid = (lo + hi) / 2
        test = polynomial(mid)
        if test == 0:
            return Interval.point(mid)
        if test * sign_at_lo > 0:
            lo = mid
        else:
            hi = mid
    return Interval(lo, hi)
