"""Check the cost recurrence and the list lengths used in the induction."""

from itertools import accumulate, pairwise


def costs(n):
    if n < 4:
        raise ValueError("The construction starts at four states.")
    values = []
    while n >= 7:
        n -= 3
        values.append(n - n % 2)
    return [*values, n - 2]


def one_row(n, r):
    return min(n + costs(n)[0], 2 * n - 1 - r)


def matching_weight(choices):
    """Enumerate possible occupied groups in the small examples of Figure 1."""
    occupied = {frozenset()}
    for allowed in choices:
        occupied |= {
            used | {cost} for used in occupied for cost in allowed if cost not in used
        }
    return max(map(sum, occupied))


def check_orders():
    for n in range(4, 501):
        entries = costs(n)
        assert len(entries) == (n - 1) // 3
        assert all(a > b for a, b in pairwise(entries))
        assert n + sum(entries) == 2 + (n * n + 2 * n + 3 * (n % 2)) // 6
        assert n + entries[0] < 2 * n
        assert n + sum(entries) <= (n + 1) ** 2 // 4
        if n < 7:
            continue

        m, t = n - 3, entries[0]
        remaining = m + 1 if m % 2 == 0 else m
        assert remaining >= 5 and t == remaining - 1
        assert 2 * m + 2 <= n + t <= 2 * n - 3
        # The second old cost is the largest possible cost of a new
        # old group when two or more starts remain to be covered.
        if len(entries) >= 3:
            assert 3 + entries[2] <= t
        for r in range(3, n):
            assert 3 + one_row(m, r - 3) <= one_row(n, r)

    entries = costs(30)
    assert entries == [26, 24, 20, 18, 14, 12, 8, 6, 4]
    orders = [30 + total for total in accumulate(entries)]
    assert orders == [56, 80, 100, 118, 132, 144, 152, 158, 162]
    left = [(26, 24), (20, 4), (20, 4)]
    right = [(26, 24), (20, 4, 26), (20, 4)]
    assert 30 + matching_weight(left) == 80
    assert 30 + matching_weight(right) == 100
    assert 30 + matching_weight([(26, 4)] * 2) == 60
    assert [matching_weight([entries] * p) + 30 for p in range(1, 10)] == orders
    assert 30 + (orders[-1] - 1) - 1 == 190
    print("Orders at size 30:", *orders)
