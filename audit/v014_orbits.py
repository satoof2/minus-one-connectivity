"""Replay the V-014 orbit certificates without invoking a path search."""
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path


def replay(row):
    orbit, start, end, common, path = row.split(" | ")
    state = Counter(start.split())
    goal = Counter(end.split())
    if common != "-":
        state[common] += 1
        goal[common] += 1
    for move in path.split():
        sign, *digits = move
        assert len(digits) == 6 and sign in "+-"
        pairs = [digits[t:t + 2] for t in (0, 2, 4)]
        assert all("1" <= a < b <= "8" for a, b in pairs)
        for bits in product((0, 1), repeat=3):
            cell = "".join(pair[b] for pair, b in zip(pairs, bits))
            state[cell] += (1 if sign == "+" else -1) * (-1) ** sum(bits)
        assert sum(max(0, -v) for v in state.values()) <= 1, (orbit, move)
    assert state == goal, orbit
    return orbit, common


def check_sparse_component(row):
    _, start, end, _, _ = row.split(" | ")
    # Nonnegative states have total 12, so an offset of 1 fits in a byte.
    cells = ["".join(p) for p in product("1234", repeat=3)]
    def encode(words):
        counts = Counter(words.split())
        return bytes(1 + counts[c] for c in cells)
    moves = []
    for pairs in product(combinations("1234", 2), repeat=3):
        cube = [cells.index("".join(p)) for p in product(*pairs)]
        for sign in (-1, 1):
            moves.append([(index, sign * (-1) ** b.bit_count())
                          for b, index in enumerate(cube)])
    initial = encode(start)
    seen = {initial}
    pending = [initial]
    while pending:
        current = pending.pop()
        for move in moves:
            nxt = list(current)
            for index, step in move:
                nxt[index] += step
            if min(nxt) < 0 or nxt.count(0) > 1:
                continue
            key = bytes(nxt)
            if key not in seen:
                pending.append(key)
                seen.add(key)
    assert len(seen) == 13 and encode(end) not in seen


if __name__ == "__main__":
    rows = Path(__file__).with_name("v014-orbits.txt").read_text().splitlines()[1:]
    branches = defaultdict(list)
    for row in rows:
        orbit, common = replay(row)
        branches[orbit].append(common)
    assert set(branches) == {f"AT{i:02}" for i in range(1, 30)} | {"HM15"}
    assert branches.pop("AT27") == ["113", "213", "313", "413"]
    assert all(v == ["-"] for v in branches.values())
    check_sparse_component(next(row for row in rows if row.startswith("AT27 ")))
    print(f"{len(rows)} paths verified; sparse component has 13 states")
