"""Match a database no3way-03-04-K.mar to certified single-defect paths."""
import argparse
from collections import Counter
from itertools import permutations
from pathlib import Path

from v014_orbits import replay


def layer_key(entries):
    return tuple(sorted(entries[offset:offset + 12] for offset in range(0, len(entries), 12)))


def certified_keys(layers):
    keys = {}
    for row in Path(__file__).with_name("v014-orbits.txt").read_text().splitlines()[1:]:
        orbit, negative, positive, common, _ = row.split(" | ")
        if common != "-":
            continue
        replay(row)
        signed = Counter(positive.split())
        signed.subtract(negative.split())
        for axes in permutations(range(3)):
            cells = [(tuple(int(cell[t]) - 1 for t in axes), v) for cell, v in signed.items()]
            if any(any(a >= b for a, b in zip(cell, (3, 4, layers))) for cell, _ in cells):
                continue
            for rows in permutations(range(3)):
                for cols in permutations(range(4)):
                    entries = [0] * (12 * layers)
                    for (i, j, k), value in cells:
                        entries[12 * k + 3 * cols[j] + rows[i]] = value
                    for sign in (-1, 1):
                        key = layer_key(bytes(128 + sign * x for x in entries))
                        keys[key] = orbit
    return keys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("basis", type=Path)
    args = parser.parse_args()
    with args.basis.open("rb") as stream:
        count, width = map(int, stream.readline().split())
        layers, remainder = divmod(width, 12)
        assert not remainder
        keys = certified_keys(layers)
        frequencies = Counter()
        for number, line in enumerate(stream, 1):
            entries = bytes(128 + int(x) for x in line.split())
            assert len(entries) == width
            key = layer_key(entries)
            if key not in keys:
                raise ValueError(f"Unmatched generator on data row {number}: {line.decode().strip()}")
            frequencies[keys[key]] += 1
        assert frequencies.total() == count
    print(f"3x4x{layers}: {count} generators covered by {len(frequencies)} verified orbit types")


if __name__ == "__main__":
    main()
