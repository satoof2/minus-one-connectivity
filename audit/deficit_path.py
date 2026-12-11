"""Construct general small-deficit paths by hierarchical rounding of layer prefixes."""
import argparse
import json
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

from check import check, endpoints
from generate import cycle_edges, split


def quarter_waypoint(prefixes, x, time, rows, cols):
    """Derandomize independent unbiased matrix roundings, one cycle at a time."""
    d = time.denominator
    floors, residues = [], []
    for prefix in prefixes:
        pairs = [divmod(time.numerator * p, d) for p in prefix]
        floors.append([a for a, _ in pairs])
        residues.append([b for _, b in pairs])
    equal = [[a == b + v for a, b, v in zip(floors[k], floors[k+1], layer)]
             for k, layer in enumerate(x)]
    for k in range(1, len(x)):
        values = residues[k]
        cost = [(d - right if er else 0) - (left if el else 0)
                for left, right, el, er in zip(residues[k-1], residues[k+1],
                                               equal[k-1], equal[k])]
        while True:
            graph = defaultdict(list)
            for index, v in enumerate(values):
                if 0 < v < d:
                    i, j = divmod(index, cols)
                    graph[i].append(rows+j)
                    graph[rows+j].append(i)
            if not graph:
                break
            cycle = cycle_edges(graph, cols, rows)
            direction = -1 if sum(cost[idx]*s for idx, s in cycle) > 0 else 1
            step = min(d-values[idx] if direction*s > 0 else values[idx]
                       for idx, s in cycle)
            for idx, s in cycle:
                values[idx] += direction*s*step
    return [[a + b//d for a, b in zip(fs, rs)] for fs, rs in zip(floors, residues)]


def fractional_groups(block):
    """Maximal constant nonintegral intervals, separately for each strand."""
    groups = []
    for idx in range(len(block[0])):
        a = 0
        while a < len(block):
            value = block[a][idx]
            b = a + 1
            while b < len(block) and block[b][idx] == value:
                b += 1
            if value.denominator != 1:
                groups.append((idx, a, b))
            a = b
    return groups


def axpy(vector, factor, other):
    for key, val in other.items():
        new = vector.get(key, 0) + factor*val
        if new:
            vector[key] = new
        else:
            vector.pop(key, None)


def dependence(groups, rows, cols):
    """Exact column elimination with witnesses for layerwise row/column sums."""
    basis = {}
    for g, (idx, a, b) in enumerate(groups):
        i, j = divmod(idx, cols)
        column = {(k, v): Fraction(1) for k in range(a, b) for v in (i, rows+j)}
        witness = {g: Fraction(1)}
        while column:
            pivot = min(column)
            if pivot not in basis:
                basis[pivot] = (column, witness)
                break
            old, coeff = basis[pivot]
            factor = -column[pivot]/old[pivot]
            axpy(column, factor, old)
            axpy(witness, factor, coeff)
        else:
            return witness
    raise AssertionError("group count exceeds the rank bound")


def coarsen(block, rows, cols, rank):
    """Freeze integer entries and merge equal runs until few groups survive."""
    while True:
        groups = fractional_groups(block)
        if len(groups) <= len(block)*rank:
            return
        direction = dependence(groups, rows, cols)
        # Only changed strands can meet a box wall or a neighboring group.
        speeds = {}
        steps = []
        for g, speed in direction.items():
            idx, a, b = groups[g]
            frac = block[a][idx] % 1
            steps.append((1-frac)/speed if speed > 0 else -frac/speed)
            for k in range(a,b):
                speeds[k,idx] = speed
        for k, idx in speeds:
            for left in (k-1,k):
                if 0 <= left < len(block)-1:
                    closing = speeds.get((left,idx),0) - speeds.get((left+1,idx),0)
                    if closing > 0:
                        steps.append((block[left+1][idx]-block[left][idx])/closing)
        step = min(steps)
        assert step > 0
        for (k, idx), speed in speeds.items():
            block[k][idx] += step*speed


def hierarchical_waypoint(prefixes, x, time, rows, cols, rank):
    # Absolute cumulative masses are monotone and have integral line sums.
    base = [[0]*(rows*cols)]
    for layer in x:
        base.append([a+b for a,b in zip(base[-1],layer)])
    block = [[Fraction(a)+time*p for a,p in zip(b,cut)]
             for b,cut in zip(base,prefixes)]

    def visit(part):
        if len(part) == 1:
            layer = part[0]
            while True:
                graph = defaultdict(list)
                for idx, v in enumerate(layer):
                    if v.denominator != 1:
                        i, j = divmod(idx, cols)
                        graph[i].append(rows+j)
                        graph[rows+j].append(i)
                if not graph:
                    return
                cycle = cycle_edges(graph, cols, rows)
                step = min((-s*layer[idx]) % 1 for idx,s in cycle)
                for idx,s in cycle:
                    layer[idx] += s*step
        coarsen(part, rows, cols, rank)
        mid = len(part)//2
        visit(part[:mid])
        visit(part[mid:])

    if len(block) > 2:
        visit(block[1:-1])
    return [[int(v)-a for v,a in zip(layer,b)] for layer,b in zip(block,base)]


def projection_rank(x, rows, cols):
    graph = defaultdict(set)
    for idx in range(rows*cols):
        if any(layer[idx] for layer in x):
            i, j = divmod(idx, cols)
            graph[i].add(rows+j)
            graph[rows+j].add(i)
    unseen = set(graph)
    rank = len(unseen)
    while unseen:
        rank -= 1
        stack = [unseen.pop()]
        while stack:
            new = graph[stack.pop()] & unseen
            unseen.difference_update(new)
            stack.extend(new)
    return rank


def seam_bound(cuts, support, rank):
    if cuts < 2:
        return 0
    mid = cuts//2
    return (min(support, cuts*rank) + seam_bound(mid, support, rank)
            + seam_bound(cuts-mid, support, rank))


def deficit_bound(case):
    """Margin-only certificate bound for the chosen IJ projection and K order."""
    rows, cols, layers = endpoints(case)
    if min(rows, cols, layers) == 1:
        return 0
    x = case["X"]
    matrices = [[x[i][j][k] for i in range(rows) for j in range(cols)]
                for k in range(layers)]
    row_layers = [{k for k in range(layers) if any(cell[k] for cell in row)}
                  for row in x]
    col_layers = [{k for k in range(layers) if any(row[j][k] for row in x)}
                  for j in range(cols)]
    support = span = 0
    for i, row in enumerate(x):
        for j, strand in enumerate(row):
            if any(strand):
                support += 1
                allowed = row_layers[i] & col_layers[j]
                span += max(0, max(allowed)-min(allowed)-1)
    rank = projection_rank(matrices, rows, cols)
    if not support:
        return 0
    waypoint_cap = min(span//4, seam_bound(layers-1, support, rank))
    return waypoint_cap + 2*support + min(rows, cols)-2


def layer_costs(q, x):
    return [sum(v + b - a < 0 for v, a, b in zip(layer, q[k], q[k+1]))
            for k, layer in enumerate(x)]


def generate_deficit(case):
    rows, cols, layers = endpoints(case)
    x, y = [[[case[key][i][j][k] for i in range(rows) for j in range(cols)]
             for k in range(layers)] for key in ("X", "Y")]
    prefixes = [[0]*(rows*cols)]
    for a, b in zip(x, y):
        prefixes.append([p+v-u for p, u, v in zip(prefixes[-1], a, b)])
    times = {Fraction(1)}
    for size in {abs(p) for cut in prefixes for p in cut if p}:
        times.update(Fraction(s, size) for s in range(1, size))
    current = [[0]*(rows*cols) for _ in prefixes]
    state = [a.copy() for a in x]
    moves = []
    rank = projection_rank(x, rows, cols)
    for t in sorted(times):
        candidates = [quarter_waypoint(prefixes, x, t, rows, cols),
                      hierarchical_waypoint(prefixes, x, t, rows, cols, rank)]
        goal = min(candidates, key=lambda q: sum(layer_costs(q, x)))
        # Layer k owns its right cut, including the fixed final cut.
        partial = [0]
        for old, new in zip(layer_costs(current, x), layer_costs(goal, x)):
            partial.append(partial[-1] + new - old)
        start = max(range(layers), key=partial.__getitem__)
        for offset in range(layers):
            k = (start + offset) % layers
            cut = current[k+1]
            while cut != goal[k+1]:
                graph = defaultdict(list)
                for idx, (a,b) in enumerate(zip(cut, goal[k+1])):
                    i, j = divmod(idx, cols)
                    if b > a:
                        graph[i].append(rows+j)
                    elif b < a:
                        graph[rows+j].append(i)
                cycle = cycle_edges(graph, cols, rows)
                split(cycle, state, k, cols, moves)
                for idx, s in cycle:
                    cut[idx] += s
        assert current == goal
    return moves


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=Path)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    case = json.loads(args.case.read_text())
    moves = generate_deficit(case)
    check(case, moves)
    args.certificate.write_text(json.dumps(moves) + "\n")
    print(f"{len(moves)} moves, certified deficit bound {deficit_bound(case)}")
