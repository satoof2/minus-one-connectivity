"""Regression checks for the general V-015 construction."""
import json
import random
from copy import deepcopy
from fractions import Fraction
from itertools import product
from pathlib import Path

import exercise
from check import check, endpoints
from deficit_path import (coarsen, deficit_bound, fractional_groups, generate_deficit,
                          hierarchical_waypoint, layer_costs, projection_rank, seam_bound)


def replay(case):
    moves = generate_deficit(case)
    check(case, moves)
    table = deepcopy(case["X"])
    deficit = peak = 0
    for a,b,c,d,e,f,s in moves:
        for i,j,k in product((a,b),(c,d),(e,f)):
            before = table[i][j][k]
            table[i][j][k] += s*(-1)**((i == b)+(j == d)+(k == f))
            deficit += (table[i][j][k] < 0) - (before < 0)
        peak = max(peak, deficit)
    assert peak <= deficit_bound(case)
    return len(moves), peak


def inspect_waypoint(case, time):
    rows, cols, layers = endpoints(case)
    prefixes = [[0]*(rows*cols)]
    x = []
    for k in range(layers):
        layer = [case["X"][i][j][k] for i in range(rows) for j in range(cols)]
        y = [case["Y"][i][j][k] for i in range(rows) for j in range(cols)]
        prefixes.append([p+b-a for p,a,b in zip(prefixes[-1],layer,y)])
        x.append(layer)
    rank = projection_rank(x, rows, cols)
    q = hierarchical_waypoint(prefixes, x, time, rows, cols, rank)
    for cut,prefix in zip(q,prefixes):
        assert all(abs(a-time*b) < 1 for a,b in zip(cut,prefix))
        assert all(sum(cut[i*cols:(i+1)*cols]) == 0 for i in range(rows))
        assert all(sum(cut[j::cols]) == 0 for j in range(cols))
    assert sum(layer_costs(q,x)) <= seam_bound(layers-1, rows*cols, rank)


if __name__ == "__main__":
    # Each group initially has one cell. Force nontrivial rank reduction.
    block = [[Fraction(1,2)]*36, [Fraction(3,2)]*36]
    coarsen(block, 6, 6, 11)
    assert len(fractional_groups(block)) <= 22
    assert all(a <= b for a,b in zip(*block))
    for layer, total in zip(block, [3,9]):
        assert all(sum(layer[i*6:(i+1)*6]) == total for i in range(6))
        assert all(sum(layer[j::6]) == total for j in range(6))

    exercise.replay = replay
    print("binary endpoint pairs", exercise.binary_pairs())
    rng = random.Random(1501)
    for n in range(48):
        dims = [(4,4,5),(3,5,4),(5,5,5),(2,4,3)][n%4]
        case = exercise.random_case(rng, dims)
        inspect_waypoint(case, Fraction(3,7))
        replay(case)
    print("random certificates and hierarchical waypoints", 48)
    case = json.loads(Path(__file__).with_name("example.json").read_text())
    print("example (moves, peak)", replay(case))
