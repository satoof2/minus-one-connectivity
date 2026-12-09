"""Construct a path using exact prefix rounding and chord splitting."""
import argparse
import json
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from check import endpoints


def cycle_edges(graph, cols, rows):
    # Vertices 0..rows-1 are rows; the remainder represent columns.
    walk = []
    seen = {}
    vertex = next(iter(graph))
    previous = None
    while vertex not in seen:
        seen[vertex] = len(walk)
        walk.append(vertex)
        neighbor = next(w for w in graph[vertex] if w != previous)
        previous, vertex = vertex, neighbor
    cycle = walk[seen[vertex]:]
    edges = []
    for a,b in zip(cycle, cycle[1:] + cycle[:1]):
        i,j = min(a,b), max(a,b)-rows
        edges.append((i*cols+j, 1 if a < rows else -1))
    return edges


def rounded(prefix, time, rows, cols):
    # Keep all values as numerators over the same positive denominator.
    denom = time.denominator
    values = [time.numerator*x for x in prefix]
    while True:
        graph = defaultdict(list)
        for idx, value in enumerate(values):
            if value % denom:
                i,j = divmod(idx, cols)
                graph[i].append(rows+j)
                graph[rows+j].append(i)
        if not graph:
            return [v//denom for v in values]
        edges = cycle_edges(graph, cols, rows)
        step = min((-sign*values[idx]) % denom for idx,sign in edges)
        for idx,sign in edges:
            values[idx] += sign*step


def split(edges, state, k, cols, moves):
    # Each subcycle is an ordered list of (matrix index, signed update).
    pending = [edges]
    while pending:
        cycle = pending.pop()
        if len(cycle) == 4:
            cells = dict(cycle)
            positions = [divmod(idx, cols) for idx in cells]
            a,b = sorted({i for i,j in positions})
            c,d = sorted({j for i,j in positions})
            moves.append([a,b,c,d,k,k+1,cells[a*cols+c]])
            for idx,sign in cycle:
                state[k][idx] += sign
                state[k+1][idx] -= sign
            continue
        # The first three edges determine three sides of one rectangle.
        first,second,third = [divmod(idx, cols) for idx,sign in cycle[:3]]
        chord_row = first[0] if first[0] != second[0] else third[0]
        chord_col = first[1] if first[1] != second[1] else third[1]
        chord = chord_row*cols+chord_col
        sign = -cycle[0][1]
        rectangle = cycle[:3] + [(chord,sign)]
        rest = [(chord,-sign)] + cycle[3:]
        donor = k if sign < 0 else k+1
        if state[donor][chord] >= 0:
            pending.extend([rest, rectangle])
        else:
            pending.extend([rectangle, rest])


def generate(case):
    rows,cols,layers = endpoints(case)
    x,y = case["X"],case["Y"]
    state = [[x[i][j][k] for i in range(rows) for j in range(cols)] for k in range(layers)]
    prefixes = []
    accum = [0]*(rows*cols)
    for k in range(layers-1):
        accum = [accum[i*cols+j]+y[i][j][k]-x[i][j][k] for i in range(rows) for j in range(cols)]
        prefixes.append(accum)
    times = {Fraction(1)}
    for size in {abs(v) for p in prefixes for v in p if v}:
        times.update(Fraction(n,size) for n in range(1,size))
    current = [[0]*(rows*cols) for p in prefixes]
    moves = []
    for time in sorted(times):
        for k,prefix in enumerate(prefixes):
            goal = rounded(prefix,time,rows,cols)
            while current[k] != goal:
                graph = defaultdict(list)
                for idx,(old,new) in enumerate(zip(current[k],goal)):
                    i,j = divmod(idx,cols)
                    if new > old:
                        graph[i].append(rows+j)
                    elif new < old:
                        graph[rows+j].append(i)
                cycle = cycle_edges(graph,cols,rows)
                split(cycle,state,k,cols,moves)
                for idx,sign in cycle:
                    current[k][idx] += sign
    return moves


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=Path)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    moves = generate(json.loads(args.case.read_text()))
    args.certificate.write_text(json.dumps(moves)+"\n")
