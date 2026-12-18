"""Small determinants and interval versions of the list tests."""

from itertools import pairwise

from intervals import Interval


def determinant(matrix):
    if not matrix:
        return 1
    return sum(
        (-1) ** j
        * entry
        * determinant(tuple(row[:j] + row[j + 1 :] for row in matrix[1:]))
        for j, entry in enumerate(matrix[0])
        if entry
    )


def det_at(matrix, z):
    return determinant(
        tuple(
            tuple(z * (i == j) - a for j, a in enumerate(row))
            for i, row in enumerate(matrix)
        )
    )


def apply(matrix, node, vector):
    """Multiply by H - node I, with the input vector on the right."""
    return [
        sum(a * x for a, x in zip(row, vector, strict=True)) - node * vector[i]
        for i, row in enumerate(matrix)
    ]


def columns(matrix, nodes):
    """Columns at degrees zero through length minus one, in sorted order."""
    ordered = sorted(nodes, key=lambda x: x.lo)
    for x, y in pairwise(ordered):
        assert x.hi < y.lo or x.lo == x.hi == y.lo == y.hi
    v = [Interval.point(i == 0) for i in range(len(matrix))]
    yield v
    for node in ordered[:-1]:
        v = apply(matrix, node, v)
        yield v
