"""Verify the four-layer sufficient condition on every row of a 4x4x4 .mar file."""
import hashlib
import itertools
import sys
from collections import Counter
from pathlib import Path


def lines(axis):
    for fixed in itertools.product(range(4), repeat=2):
        indices = []
        for layer in range(4):
            cell = list(fixed)
            cell.insert(axis, layer)
            i, j, k = cell
            indices.append(16 * i + 4 * j + k)
        yield indices


axis_lines = [list(lines(axis)) for axis in range(3)]


def certified(vector):
    for axis in axis_lines:
        first = set(range(4))
        last = set(range(4))
        for line in axis:
            for layer, index in enumerate(line):
                if vector[index] > 1:
                    first.discard(layer)
                if vector[index] < -1:
                    last.discard(layer)
        if any(a != c for a in first for c in last):
            return True
    return False


def verify(path):
    degrees = Counter()
    digest = hashlib.sha256()
    with path.open("rb") as source:
        header = next(source)
        digest.update(header)
        if list(map(int, header.split())) != [148968, 64]:
            raise ValueError("unexpected basis dimensions")
        for number, row in enumerate(source, 1):
            digest.update(row)
            vector = list(map(int, row.split()))
            if len(vector) != 64 or any(sum(vector[i] for i in line) for axis in axis_lines for line in axis):
                raise ValueError(f"invalid move at row {number}")
            if not certified(vector):
                raise ValueError(f"four-layer certificate missing at row {number}")
            degrees[sum(x for x in vector if x > 0)] += 1
    if sum(degrees.values()) != 148968:
        raise ValueError("incomplete basis file")
    print("certified by degree", sorted(degrees.items()))
    print("SHA-256", digest.hexdigest())


if __name__ == "__main__":
    verify(Path(sys.argv[1]))
