"""Check the strictly positive torus obstruction (requires NumPy)."""
import argparse
from collections import Counter, defaultdict

import numpy as np


def verify(m, scale):
    assert 1 <= scale <= 10**6
    assert m >= 6 and m % 6 == 0
    n = m * m // 3
    size = 2 * n
    vertices = [(x, y) for x in range(m) for y in range(m)]
    parts = [[v for v in vertices if sum(v) % 3 == color] for color in range(3)]
    labels = [{v: i for i, v in enumerate(part)} for part in parts]
    edge_faces = defaultdict(list)
    face_at = {}
    by_layer = [[[], []] for _ in range(n)]
    for x, y in vertices:
        corner = ((x + 1) % m, (y + 1) % m)
        for side, middle in enumerate((((x + 1) % m, y), (x, (y + 1) % m))):
            triangle = sorted(((x, y), middle, corner), key=lambda v: sum(v) % 3)
            a, b, k = (labels[i][v] for i, v in enumerate(triangle))
            b += n
            face = (k, a, b)
            face_at[x, y, side] = face
            by_layer[k][side].append((a, b))
            for edge in [('ab', a, b), ('ak', a, k), ('bk', b, k)]:
                edge_faces[edge].append(face)
    assert len(edge_faces) == 3 * m * m
    adjacency = set()
    for pair in edge_faces.values():
        assert len(pair) == 2
        adjacency.add(frozenset(pair))
    for x, y in vertices:
        for dx, dy in ((1, 0), (0, -1)):
            nx, ny = (x + dx) % m, (y + dy) % m
            bridge = face_at[nx, ny, 1]
            assert frozenset((face_at[x, y, 0], bridge)) in adjacency
            assert frozenset((bridge, face_at[nx, ny, 0])) in adjacency

    costs = np.full((size, size), 2, dtype=np.int8)
    np.fill_diagonal(costs, 0)
    # Each edge gets its own exact linear form: ell_e minus its two face cells.
    # Accumulate absolute coefficients AFTER cancelling within each form.
    load = np.zeros((3 * n, size, size), dtype=np.uint16)
    for (kind, u, v), faces in edge_faces.items():
        coeff = Counter()
        if kind == 'ab':
            costs[u, v] = 1
            for t in range(3 * n):
                coeff[t, u, v] += 1
            for i in range(size):
                coeff[n + u, i, v] -= 1
                coeff[n + u, v, i] += 1
        else:
            sign = 1 if kind == 'ak' else -1
            for i in range(size):
                coeff[v, u, i] += sign
                coeff[v, i, u] -= sign
        for face in faces:
            coeff[face] -= 1
        idx = np.asarray(list(coeff))
        load[tuple(idx.T)] += np.abs(list(coeff.values())).astype(load.dtype)

    totals = [np.zeros((size, size), dtype=np.int64) for _ in range(2)]
    smallest_margin = size * scale
    weight_range = [4, 0]
    for t in range(3 * n):
        endpoints = [np.eye(size, dtype=np.int8) for _ in range(2)]
        if t < n:
            potential = np.zeros(size, dtype=np.int8)
            potential[n:] = 1
            for side in range(2):
                for a, b in by_layer[t][side]:
                    endpoints[side][a, b] = 1
                    potential[a], potential[b] = 1, 0
        else:
            d = t - n
            potential = -costs[d]
            for z in endpoints:
                z[d, :] = 1
        weights = costs - potential[:, None] + potential[None, :]
        weight_range = [min(weight_range[0], int(weights.min())),
                        max(weight_range[1], int(weights.max()))]
        x, y = (z.astype(np.int64) * scale for z in endpoints)
        assert np.array_equal(weights == 0, (x + y) > 0)
        assert not load[t][weights == 0].any()
        for axis in (0, 1):
            margin = x.sum(axis=axis)
            assert np.array_equal(margin, y.sum(axis=axis))
            smallest_margin = min(smallest_margin, int(margin.min()))
        for total, z in zip(totals, (x, y)):
            total += z
    assert np.array_equal(*totals)
    smallest_margin = min(smallest_margin, int(totals[0].min()))
    assert smallest_margin >= scale
    assert weight_range[0] >= 0 and weight_range[1] <= 4
    assert int(load.max()) <= 2
    print(f'm={m}, dimensions={size}x{size}x{3*n}, cells checked={load.size}, '
          f'min margin={smallest_margin}, weights={weight_range}, '
          f'max coefficient load={load.max()}, deficit lower bound={(m+9)//10}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--m', default=12, type=int)
    parser.add_argument('--scale', default=1, type=int)
    args = parser.parse_args()
    verify(args.m, args.scale)
