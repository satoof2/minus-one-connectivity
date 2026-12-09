"""Replay a certificate against separately supplied endpoints, using only integer arithmetic."""
import argparse
import json
from copy import deepcopy
from itertools import product
from pathlib import Path


def shape(table):
    if not isinstance(table, list) or not table:
        raise ValueError("expected a nonempty table")
    if not isinstance(table[0], list) or not table[0]:
        raise ValueError("expected nonempty rows")
    if not isinstance(table[0][0], list) or not table[0][0]:
        raise ValueError("expected nonempty layer vectors")
    cols, layers = len(table[0]), len(table[0][0])
    for row in table:
        if not isinstance(row, list) or len(row) != cols:
            raise ValueError("ragged row")
        for cell in row:
            if not isinstance(cell, list) or len(cell) != layers:
                raise ValueError("ragged layer vector")
            if any(type(value) is not int or value < 0 for value in cell):
                raise ValueError("endpoints must contain nonnegative integers")
    return len(table), cols, layers


def endpoints(case):
    x, y = case["X"], case["Y"]
    dims = shape(x)
    if shape(y) != dims:
        raise ValueError("endpoint shapes differ")
    delta = {}
    for i, j, k in product(*(range(n) for n in dims)):
        for key in ((None,j,k), (i,None,k), (i,j,None)):
            delta[key] = delta.get(key, 0) + y[i][j][k] - x[i][j][k]
    if any(delta.values()):
        raise ValueError("endpoint margins differ")
    return dims


def check(case, moves):
    dims = endpoints(case)
    if not isinstance(moves, list):
        raise ValueError("expected a list of moves")
    table = deepcopy(case["X"])
    minimum = min(min(cell) for row in table for cell in row)
    for step, move in enumerate(moves, 1):
        if not isinstance(move, list) or len(move) != 7 or any(type(x) is not int for x in move):
            raise ValueError(f"step {step}: malformed move")
        a,b,c,d,e,f,sign = move
        if not (0 <= a < b < dims[0] and 0 <= c < d < dims[1] and 0 <= e < f < dims[2] and abs(sign) == 1):
            raise ValueError(f"step {step}: invalid indices or sign")
        for i,j,k in product((a,b), (c,d), (e,f)):
            parity = (i == b) + (j == d) + (k == f)
            table[i][j][k] += sign * (-1)**parity
            value = table[i][j][k]
            if value < -1:
                raise ValueError(f"step {step}: value {value} at {(i,j,k)}")
            minimum = min(minimum, value)
    if table != case["Y"]:
        raise ValueError("final table differs from Y")
    return minimum


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=Path)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    moves = json.loads(args.certificate.read_text())
    minimum = check(json.loads(args.case.read_text()), moves)
    print(f"OK: {len(moves)} basic moves, minimum {minimum}")
