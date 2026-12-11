"""Bound the size of the smaller side of any cut of size <= 11 at m=12."""

from collections import defaultdict
from itertools import combinations


M = 12
BUDGET = 11


def check_matchings():
    incident = defaultdict(list)
    for x in range(M):
        for y in range(M):
            corner = (x, y)
            diagonal = ((x + 1) % M, (y + 1) % M)
            for kind, middle in (("U", (diagonal[0], y)), ("L", (x, diagonal[1]))):
                for edge in combinations([corner, middle, diagonal], 2):
                    incident[frozenset(edge)].append((kind, x, y))

    pairs = set()
    for faces in incident.values():
        lower, upper = sorted(faces)
        assert lower[0] == "L" and upper[0] == "U"
        pairs.add((upper[1:], lower[1:]))
    expected = {
        ((x, y), ((x + dx) % M, (y + dy) % M))
        for x in range(M) for y in range(M)
        for dx, dy in [(0, 0), (1, 0), (0, -1)]
    }
    assert pairs == expected and len(incident) == 3 * M * M


def max_area():
    # A mixed row costs at least two cut edges on its horizontal cycle.
    # Thus a pure row exists. Rotate and, if needed, complement to start empty.
    assert 2 * M > BUDGET
    best = {(0, 0): 0}  # (lower face count of last row, cost so far) -> area
    for _ in range(1, M):
        following = {}
        for (previous_lower, spent), area in best.items():
            for upper in range(M + 1):
                vertical = abs(upper - previous_lower)
                for lower in range(M + 1):
                    mixed = 0 < upper + lower < 2 * M
                    horizontal = max(2 * abs(upper - lower), 2 * int(mixed))
                    cost = spent + vertical + horizontal
                    if cost <= BUDGET:
                        key = (lower, cost)
                        following[key] = max(following.get(key, 0), area + upper + lower)
        best = following
    return max(area for (lower, cost), area in best.items() if cost + lower <= BUDGET)


if __name__ == "__main__":
    check_matchings()
    bound = max_area()
    print(f"edges={3*M*M}, cut budget={BUDGET}, area upper bound after orientation={bound}")
    assert bound < 2 * M * M - (M * M + 7)
