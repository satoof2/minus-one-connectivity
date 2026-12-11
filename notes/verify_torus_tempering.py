"""Enumerate the reachable C=2 component of the twisted torus and measure MH."""
from collections import Counter, defaultdict
from itertools import combinations
from math import sqrt

from verify_total_deficit import lattice_torus, precompute_moves, to_tuple


def component(verify_all=False):
    case, n, _ = lattice_torus((4, 2), (-1, 4))
    moves = precompute_moves(n)
    pair_moves = defaultdict(list)
    for mid, (_, _, minus) in enumerate(moves):
        for pair in combinations(sorted(minus), 2):
            pair_moves[pair].append(mid)

    def encode(table):
        return bytes(v + 1 for v in to_tuple(table, (n, n, n)))

    states = [encode(case["X"])]
    ids = {states[0]: 0}
    levels = []
    edges = []
    for i, state in enumerate(states):
        r = state.count(0)
        levels.append(r)
        positive = [j for j, v in enumerate(state) if v > 1]
        candidates = set()
        for pair in combinations(positive, 2):
            candidates.update(pair_moves.get(pair, ()))
        for mid in candidates:
            _, plus, minus = moves[mid]
            if any(state[j] == 0 for j in minus):
                continue
            if r + sum(state[j] == 1 for j in minus) - sum(state[j] == 0 for j in plus) > 2:
                continue
            nxt = bytearray(state)
            for j in plus:
                nxt[j] += 1
            for j in minus:
                nxt[j] -= 1
            key = bytes(nxt)
            if key not in ids:
                ids[key] = len(states)
                states.append(key)
            if i < ids[key]:
                edges.append((i, ids[key]))
    goal = ids[encode(case["Y"])]
    assert levels.count(0) == 2 and levels[goal] == 0
    if verify_all:
        # Independently test all signed cubes, without the positive-pair index.
        import numpy as np
        plus = np.array([p for _, p, _ in moves])
        minus = np.array([m for _, _, m in moves])
        adjacency = [set() for _ in states]
        for i, j in edges:
            adjacency[i].add(j)
            adjacency[j].add(i)
        for i, state in enumerate(states):
            values = np.frombuffer(state, dtype=np.uint8)
            dec, inc = values[minus], values[plus]
            deficit = levels[i] + (dec == 1).sum(axis=1) - (inc == 0).sum(axis=1)
            valid = (dec.min(axis=1) > 0) & (deficit <= 2)
            neighbors = set()
            for mid in np.flatnonzero(valid):
                nxt = values.copy()
                nxt[plus[mid]] += 1
                nxt[minus[mid]] -= 1
                neighbors.add(ids[nxt.tobytes()])
            assert neighbors == adjacency[i]
    return levels, edges, goal, len(moves)


def measure(levels, edges, goal, proposals, weights):
    import numpy as np
    from scipy.sparse import coo_matrix
    from scipy.sparse.linalg import spsolve

    u = np.array([weights[r] for r in levels])
    a, b = np.array(edges).T
    c = np.minimum(u[a], u[b]) / proposals
    lap = coo_matrix((np.r_[c,c,-c,-c], (np.r_[a,b,a,b], np.r_[a,b,b,a])),
                     shape=(len(u), len(u))).tocsr()
    keep = np.arange(len(u)) != goal
    grounded = lap[keep][:, keep]
    source = np.zeros(len(u))
    source[0] = 1
    hit, voltage = spsolve(grounded, np.column_stack((u[keep], source[keep]))).T
    for sol, rhs in [(hit, u[keep]), (voltage, source[keep])]:
        assert np.max(np.abs(grounded @ sol - rhs)) < 1e-7 * max(rhs)
    mass = u.sum()
    p = 2*u[0]/mass
    resistance = voltage[0]
    return p, hit[0], 1/(mass*resistance/2 - 1/p)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify-all", action="store_true",
                        help="compare each adjacency list with all signed basic moves")
    levels, edges, goal, proposals = component(parser.parse_args().verify_all)
    h = Counter(levels)
    print(h, "edges", len(edges), "proposals", proposals, flush=True)
    critical = 6*h[0]/(h[1] + sqrt(h[1]**2 + 12*h[0]*h[2]))
    for lam in [0.1, 0.25, critical, 1.0]:
        print(lam, measure(levels, edges, goal, proposals, [1, lam, lam**2]))
    print("flat", measure(levels, edges, goal, proposals, [1/h[r] for r in range(3)]))
    # Keep the nonnegative mass at 1/4 and vary the mass of level one.
    from scipy.optimize import minimize_scalar

    def at_share(share):
        weights = [1, 3*h[0]*share/h[1], 3*h[0]*(1-share)/h[2]]
        return measure(levels, edges, goal, proposals, weights)

    fit = minimize_scalar(lambda share: -at_share(share)[2],
                          bounds=(0, 1), method="bounded")
    assert fit.success
    print("level-one share of defect mass", fit.x, at_share(fit.x))
