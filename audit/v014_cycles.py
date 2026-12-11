"""Replay single-defect paths and emit the complete 3-by-4 cycle coverage test."""
import argparse
from collections import Counter
from itertools import combinations, permutations, product
import json
from pathlib import Path


def mask(cells):
    return sum(1 << (4 * i + j) for i, j in cells)


def cycle_types():
    types = set()
    for size in (2, 3):
        for rows in combinations(range(3), size):
            for cols in combinations(range(4), size):
                matches = [mask(zip(rows, order)) for order in permutations(cols)]
                types.update((x, y) for x, y in permutations(matches, 2) if not x & y)
    return sorted(types)


def verify_path(types, moves):
    assert len(moves) <= 8
    layers = [[(x >> t) & 1 for t in range(12)] for x, _ in types]
    for a, b, c, d, e, f, sign in moves:
        assert 0 <= a < b < 3 and 0 <= c < d < 4 and 0 <= e < f < len(layers)
        assert sign in (-1, 1)
        for u, v, w in product(range(2), repeat=3):
            t = 4 * (a, b)[u] + (c, d)[v]
            layers[(e, f)[w]][t] += sign * (-1) ** (u + v + w)
        assert sum(max(-x, 0) for layer in layers for x in layer) <= 1
    assert all(x >= 0 for layer in layers for x in layer)
    assert any(value > 0 and (y >> t) & 1
               for layer, (_, y) in zip(layers, types) for t, value in enumerate(layer))


def orbit_patterns(types):
    index = {cycle: i for i, cycle in enumerate(types)}
    certificates = Path(__file__).with_name('v014-cycle-paths.jsonl').read_text().splitlines()
    patterns = set()
    for line in certificates:
        cert = json.loads(line)
        cycles = [tuple(pair) for pair in cert['cycles']]
        assert all(pair in index for pair in cycles)
        verify_path(cycles, cert['moves'])
        for rows, cols in product(permutations(range(3)), permutations(range(4))):
            def transform(x):
                return mask((rows[t // 4], cols[t % 4]) for t in range(12) if (x >> t) & 1)
            image = [(transform(x), transform(y)) for x, y in cycles]
            for orientation in (image, [(y, x) for x, y in image]):
                patterns.add(tuple(sorted(index[pair] for pair in orientation)))
    return patterns, len(certificates)


def coverage_formula(types, patterns):
    # A satisfying assignment would be a nonempty balanced multiset avoiding all patterns.
    clauses = ['(set-logic QF_LIA)']
    names = [f'h{i}' for i in range(len(types))]
    for h in names:
        clauses.extend([f'(declare-const {h} Int)', f'(assert (>= {h} 0))'])
    clauses.append('(assert (or ' + ' '.join(f'(> {h} 0)' for h in names) + '))')
    for bit in range(12):
        pos = [h for h, (_, y) in zip(names, types) if (y >> bit) & 1]
        neg = [h for h, (x, _) in zip(names, types) if (x >> bit) & 1]
        clauses.append(f"(assert (= (+ {' '.join(pos)}) (+ {' '.join(neg)})))")
    for p in sorted(patterns):
        smaller = ' '.join(f'(< {names[t]} {v})' for t, v in Counter(p).items())
        clauses.append(f'(assert (or {smaller}))')
    return '\n'.join(clauses) + '\n(check-sat)\n'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('smt2', type=Path, help='output SMT-LIB file for an independent solver')
    args = parser.parse_args()
    types = cycle_types()
    patterns, count = orbit_patterns(types)
    args.smt2.write_text(coverage_formula(types, patterns))
    print(f'{len(types)} cycle types, {count} paths verified, {len(patterns)} multiset patterns')
