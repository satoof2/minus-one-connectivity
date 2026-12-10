"""Generate a deficit-at-most-one certificate on an IJ cactus projection."""
import argparse
import json
from pathlib import Path

from check import check, endpoints
from generate import split


def fundamental_cycles(x, rows, cols):
    tree = [[] for _ in range(rows + cols)]
    used = set()
    cycles = []
    for i in range(rows):
        for j in range(cols):
            if not any(x[i][j]):
                continue
            end = rows + j
            parent = {i: None}
            stack = [i]
            while stack and end not in parent:
                v = stack.pop()
                for w in tree[v]:
                    if w not in parent:
                        parent[w] = v
                        stack.append(w)
            if end not in parent:
                tree[i].append(end)
                tree[end].append(i)
                continue
            vertices = [end]
            while vertices[-1] != i:
                vertices.append(parent[vertices[-1]])
            cycle = []
            for a, b in zip(vertices, vertices[1:] + [end]):
                idx = min(a, b) * cols + max(a, b) - rows
                if idx in used:
                    raise ValueError("overlapping fundamental cycles on IJ projection")
                used.add(idx)
                cycle.append((idx, 1 if a < rows else -1))
            cycles.append(cycle)
    return cycles


def generate_cactus(case):
    rows, cols, layers = endpoints(case)
    x, y = case["X"], case["Y"]
    moves = []
    for cycle in fundamental_cycles(x, rows, cols):
        i, j = divmod(cycle[0][0], cols)
        amounts = [cycle[0][1] * (y[i][j][k] - x[i][j][k]) for k in range(layers)]
        donors = iter(k for k in range(layers) if amounts[k] < 0
                      for _ in range(-amounts[k]))
        for k, amount in enumerate(amounts):
            for _ in range(amount):
                other = next(donors)
                lo, hi = sorted((k, other))
                oriented = [(idx, sign if lo == k else -sign) for idx, sign in cycle]
                # Zero scratch layers choose the forward fan order at every fresh chord.
                scratch = [[0] * (rows * cols) for _ in range(2)]
                fan = []
                split(oriented, scratch, 0, cols, fan)
                moves.extend([a, b, c, d, lo, hi, s] for a,b,c,d,_,_,s in fan)
    check(case, moves)
    return moves


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=Path)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    moves = generate_cactus(json.loads(args.case.read_text()))
    args.certificate.write_text(json.dumps(moves) + "\n")
