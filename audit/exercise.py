"""Reproducible finite checks, using the independent certificate replayer."""
import json
import random
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import ceil, floor
from pathlib import Path
from check import check
from generate import generate, rounded, split


def replay(case):
    return check(case, generate(case))


def binary_pairs():
    groups = defaultdict(list)
    for cells in product(range(2), repeat=12):
        table = [[list(cells[6*i+3*j:6*i+3*j+3]) for j in range(2)] for i in range(2)]
        margins = (
            tuple(sum(cell) for row in table for cell in row),
            tuple(table[0][j][k]+table[1][j][k] for j in range(2) for k in range(3)),
            tuple(table[i][0][k]+table[i][1][k] for i in range(2) for k in range(3)))
        groups[margins].append(table)
    count = 0
    for group in groups.values():
        for a,b in combinations(group,2):
            for x,y in ((a,b),(b,a)):
                replay({"X":x,"Y":y})
                count += 1
    return count


def random_case(rng, dims):
    rows,cols,layers = dims
    delta = [[[0]*layers for j in range(cols)] for i in range(rows)]
    for _ in range(25):
        axes = [rng.sample(range(n),2) for n in dims]
        amount = rng.randint(1,5)
        for a,b,c in product(range(2),repeat=3):
            delta[axes[0][a]][axes[1][b]][axes[2][c]] += amount*(-1)**(a+b+c)
    return {key:[[[max(sign*v,0) for v in cell] for cell in row] for row in delta]
            for key,sign in (("X",-1),("Y",1))}


def rounding_boxes():
    # Exhaust all pairs of breakpoints for these mixed-sign prefixes.
    for matrix in ([3,-1,-2,-4,3,1,1,-2,1], [5,-5,-5,5]):
        size = 3 if len(matrix) == 9 else 2
        times = sorted({Fraction(0), Fraction(1)} | {
            Fraction(i,abs(v)) for v in matrix if v for i in range(1,abs(v))})
        for left,right in zip(times,times[1:]):
            mid = (left+right)/2
            for time in (left,right):
                q = rounded(matrix,time,size,size)
                assert all(sum(q[i*size:(i+1)*size]) == 0 for i in range(size))
                assert all(sum(q[j::size]) == 0 for j in range(size))
                for v,z in zip(matrix,q):
                    assert floor(mid*v) <= z <= ceil(mid*v)
                    assert abs(z-time*v) < 1


def chord_orders():
    # A six-cycle with fan chord (0,1); force each possible borrowing order.
    cycle = [(0,1),(3,-1),(4,1),(7,-1),(8,1),(2,-1)]
    # First three edges use rows 0,1 and columns 0,1, so the chord is (0,1).
    for first,second in [(-1,0),(0,-1)]:
        state = [[1]*9,[1]*9]
        state[0][1],state[1][1] = first,second
        before = [row[:] for row in state]
        moves = []
        split(cycle,state,0,3,moves)
        for idx,sign in cycle:
            before[0][idx] += sign
            before[1][idx] -= sign
        assert state == before and len(moves) == 2
        # Reconstruct the value change on the chord for the first basic move.
        a,b,c,d,_,_,sign = moves[0]
        change = sign*(-1)**((0==b)+(1==d))
        assert a <= 0 <= b and c <= 1 <= d
        assert first+change >= -1 and second-change >= -1


if __name__ == "__main__":
    count = binary_pairs()
    rng = random.Random(1401)
    for n in range(48):
        dims = [(4,4,5),(3,5,4),(5,5,5),(2,4,3)][n%4]
        replay(random_case(rng,dims))
    for table in ([[[2]]], [[[0,1],[2,3]]], [[[1]],[[3]]]):
        assert generate({"X":table,"Y":table}) == []
    rounding_boxes()
    chord_orders()
    case = json.loads(Path(__file__).with_name("example.json").read_text())
    moves = generate(case)
    assert check(case,moves) == -1
    for invalid in (moves[:-1], [[0,0,0,1,0,1,1]], [moves[0]]*4 + moves):
        try:
            check(case,invalid)
        except ValueError:
            continue
        raise AssertionError("bad certificate accepted")
    print(f"OK: {count} ordered binary pairs, 48 seeded pairs, degenerate axes, both chord orders, corrupted certificates")
