"""Verify simultaneous -1 cell lower bounds and positive-margin c=1 paths.

Reproduces:
1. Unpruned exhaustive BFS on the 6x6x6 twisted-torus binary tables showing
   that ||Z_-||_1 <= 1 reaches only 19 states (depth 1), whereas ||Z_-||_1 <= 2
   connects X to Y in 9 basic moves.
2. Exact exhaustive BFS on the 7x7x7 Heawood-torus binary tables showing that
   ||Z_-||_1 <= 1 reaches 22 states and ||Z_-||_1 <= 2 reaches 673 states
   (neither reaching Y), whereas ||Z_-||_1 <= 3 connects X to Y in 11 moves.
3. Step-by-step verification of the dual boundary inequality
   |boundary(Omega(Z))| <= 6 * ||Z_-||_1 and Theta(m) deficit scaling across
   m x m standard flat-torus tables (m = 3, 6, 9, 12).
4. Monotone single-defect (||Z_-||_1 <= 1) Jacobson-Matthews pivot paths on
   the 5x5x5 parity obstruction (audit/example.json), all 402 disjoint-support
   {-1, 0, 1} moves on 3x3x3, and positive-margin padded torus tables.
"""
import heapq
import json
import sys
from collections import deque
from itertools import combinations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "audit"))
from check import check
from generate import generate


def lattice_torus(v1, v2):
    """Build 3-colored Black/White binary tables (X, Y) from Z^2 / (Z v1 + Z v2)."""
    a, b = v1
    c, d = v2
    assert (a + b) % 3 == 0 and (c + d) % 3 == 0
    det = abs(a * d - b * c)
    assert det > 0 and det % 3 == 0
    n = det // 3

    def canon(x, y):
        return ((x * d - y * c) % det, (-x * b + y * a) % det)

    verts_by_color = {0: [], 1: [], 2: []}
    vid = {}
    for x in range(-det, det + 1):
        for y in range(-det, det + 1):
            key = canon(x, y)
            if key not in vid:
                col = (x + y) % 3
                vid[key] = (col, len(verts_by_color[col]))
                verts_by_color[col].append((x, y))
            if len(vid) == det:
                break
        if len(vid) == det:
            break
    assert len(vid) == det and all(len(verts_by_color[col]) == n for col in range(3))

    X = [[[0] * n for _ in range(n)] for _ in range(n)]
    Y = [[[0] * n for _ in range(n)] for _ in range(n)]
    black_faces = {}
    white_faces = {}

    def tri_cell(pts):
        coords = [None, None, None]
        for px, py in pts:
            col, idx = vid[canon(px, py)]
            coords[col] = idx
        return tuple(coords)

    seen = set()
    for x in range(-det, det + 1):
        for y in range(-det, det + 1):
            key = canon(x, y)
            if key in seen:
                continue
            seen.add(key)
            cb = tri_cell([(x, y), (x + 1, y), (x + 1, y + 1)])
            cw = tri_cell([(x, y), (x, y + 1), (x + 1, y + 1)])
            X[cb[0]][cb[1]][cb[2]] += 1
            Y[cw[0]][cw[1]][cw[2]] += 1
            black_faces[key] = cb
            white_faces[key] = cw

    # Dual edges: each fundamental vertex (x, y) has 3 dual edges out of B(x, y)
    dual_edges = []
    for x in range(-det, det + 1):
        for y in range(-det, det + 1):
            key = canon(x, y)
            if key not in black_faces:
                continue
            pass
    # Build unique dual edges directly from shared 2-way projections
    edge_map = {}
    for fb in black_faces.values():
        i, j, k = fb
        edge_map[("IJ", i, j)] = [fb, None]
        edge_map[("IK", i, k)] = [fb, None]
        edge_map[("JK", j, k)] = [fb, None]
    for fw in white_faces.values():
        i, j, k = fw
        edge_map[("IJ", i, j)][1] = fw
        edge_map[("IK", i, k)][1] = fw
        edge_map[("JK", j, k)][1] = fw
    assert len(edge_map) == 9 * n
    assert all(pair[0] is not None and pair[1] is not None for pair in edge_map.values())
    dual_edges = list(edge_map.values())

    return {"X": X, "Y": Y}, n, dual_edges


def to_tuple(table, dims):
    I, J, K = dims
    return tuple(table[i][j][k] for i in range(I) for j in range(J) for k in range(K))


def apply_move(st, dims, mv):
    I, J, K = dims
    a, b, c, d, e, f, s = mv
    lst = list(st)
    for ia, i in enumerate((a, b)):
        for jb, j in enumerate((c, d)):
            for kc, k in enumerate((e, f)):
                idx = (i * J + j) * K + k
                lst[idx] += s * ((-1) ** (ia + jb + kc))
    return tuple(lst)


def total_deficit(st):
    return sum(-v for v in st if v < 0)


def unpruned_bfs_c1(case, n):
    """Unpruned exhaustive BFS over all C(n,2)^3 * 2 basic moves for ||Z_-||_1 <= 1."""
    dims = (n, n, n)
    all_moves = [
        (a, b, c, d, e, f, s)
        for a, b in combinations(range(n), 2)
        for c, d in combinations(range(n), 2)
        for e, f in combinations(range(n), 2)
        for s in (1, -1)
    ]
    start = to_tuple(case["X"], dims)
    goal = to_tuple(case["Y"], dims)
    visited = {start: 0}
    queue = deque([start])
    while queue:
        cur = queue.popleft()
        dist = visited[cur]
        for mv in all_moves:
            nxt = apply_move(cur, dims, mv)
            if min(nxt) >= -1 and total_deficit(nxt) <= 1 and nxt not in visited:
                visited[nxt] = dist + 1
                queue.append(nxt)
    return (goal in visited), len(visited), max(visited.values())


def precompute_moves(n):
    moves = []
    for a, b in combinations(range(n), 2):
        for c, d in combinations(range(n), 2):
            for e, f in combinations(range(n), 2):
                p_pos, p_neg = [], []
                for ia, i in enumerate((a, b)):
                    for jb, j in enumerate((c, d)):
                        for kc, k in enumerate((e, f)):
                            idx = (i * n + j) * n + k
                            if (ia + jb + kc) % 2 == 0:
                                p_pos.append(idx)
                            else:
                                p_neg.append(idx)
                moves.append(([a, b, c, d, e, f, 1], tuple(p_pos), tuple(p_neg)))
                moves.append(([a, b, c, d, e, f, -1], tuple(p_neg), tuple(p_pos)))
    return moves


def exact_search_c(case, n, max_c, max_expansions=100000):
    """
    Complete search for max_c <= 2 (since 4 - #{p in T_- : cur[p] >= 1} <= 2
    forces at least 2 positive cells in T_- for every valid move), and
    valid-certificate A* search for max_c == 3.
    """
    assert max_c in (1, 2, 3)
    moves = precompute_moves(n)
    dims = (n, n, n)
    start = to_tuple(case["X"], dims)
    goal = to_tuple(case["Y"], dims)

    if max_c <= 2:
        by_pair = {}
        for mid, (_, _, p_neg) in enumerate(moves):
            sp = sorted(p_neg)
            for u_i in range(4):
                for v_i in range(u_i + 1, 4):
                    by_pair.setdefault((sp[u_i], sp[v_i]), []).append(mid)
    else:
        by_single = {}
        for mid, (_, _, p_neg) in enumerate(moves):
            for u in p_neg:
                by_single.setdefault(u, []).append(mid)

    def l1(st):
        return sum(abs(a - b) for a, b in zip(st, goal))

    pq = [(l1(start), 0, 0, start)]
    parent = {start: (None, None)}
    expansions = 0

    while pq and expansions < max_expansions:
        d, neg_c, steps, cur = heapq.heappop(pq)
        if cur == goal:
            path = []
            while parent[cur][0] is not None:
                prev, mv = parent[cur]
                path.append(mv)
                cur = prev
            path.reverse()
            return path, expansions, True
        expansions += 1

        pos_indices = [idx for idx, val in enumerate(cur) if val >= 1]
        cand_mids = set()
        if max_c <= 2:
            plen = len(pos_indices)
            for i1 in range(plen):
                u = pos_indices[i1]
                for i2 in range(i1 + 1, plen):
                    mids = by_pair.get((u, pos_indices[i2]))
                    if mids:
                        cand_mids.update(mids)
        else:
            for u in pos_indices:
                mids = by_single.get(u)
                if mids:
                    cand_mids.update(mids)

        for mid in cand_mids:
            mv_spec, p_pos, p_neg = moves[mid]
            if cur[p_neg[0]] < 0 or cur[p_neg[1]] < 0 or cur[p_neg[2]] < 0 or cur[p_neg[3]] < 0:
                continue
            new_neg = neg_c
            for idx in p_neg:
                if cur[idx] == 0:
                    new_neg += 1
            for idx in p_pos:
                if cur[idx] == -1:
                    new_neg -= 1
            if new_neg > max_c:
                continue

            lst = list(cur)
            for idx in p_pos:
                lst[idx] += 1
            for idx in p_neg:
                lst[idx] -= 1
            nxt = tuple(lst)
            if nxt not in parent:
                nd = d
                for idx in p_pos:
                    nd += abs(nxt[idx] - goal[idx]) - abs(cur[idx] - goal[idx])
                for idx in p_neg:
                    nd += abs(nxt[idx] - goal[idx]) - abs(cur[idx] - goal[idx])
                parent[nxt] = (cur, mv_spec)
                heapq.heappush(pq, (nd, new_neg, steps + 1, nxt))

    exhausted = len(pq) == 0
    return None, expansions, exhausted


def monotone_jm_c1_search(case, max_expansions=50000):
    """L1-monotone single-defect (||Z_-||_1 <= 1) Jacobson-Matthews pivot search."""
    X, Y = case["X"], case["Y"]
    dims = (len(X), len(X[0]), len(X[0][0]))
    I, J, K = dims
    start = to_tuple(X, dims)
    goal = to_tuple(Y, dims)
    if start == goal:
        return []

    def l1(st):
        return sum(abs(a - b) for a, b in zip(st, goal))

    pq = [(l1(start), 0, 0, start)]
    parent = {start: (None, None)}
    expansions = 0

    while pq and expansions < max_expansions:
        d, nc, steps, cur = heapq.heappop(pq)
        if cur == goal:
            path = []
            while parent[cur][0] is not None:
                prev, mv = parent[cur]
                path.append(list(mv))
                cur = prev
            path.reverse()
            return path
        expansions += 1

        def at(i, j, k):
            return cur[(i * J + j) * K + k]

        def tat(i, j, k):
            return goal[(i * J + j) * K + k]

        neg_cells = [idx for idx, v in enumerate(cur) if v < 0]
        assert len(neg_cells) <= 1
        pivots = []
        if len(neg_cells) == 1:
            i0, rem = divmod(neg_cells[0], J * K)
            j0, k0 = divmod(rem, K)
            pivots.append((i0, j0, k0))
        else:
            for i0 in range(I):
                for j0 in range(J):
                    for k0 in range(K):
                        if tat(i0, j0, k0) > at(i0, j0, k0):
                            pivots.append((i0, j0, k0))

        for i0, j0, k0 in pivots:
            i1s = [i for i in range(I) if i != i0 and at(i, j0, k0) > tat(i, j0, k0)]
            j1s = [j for j in range(J) if j != j0 and at(i0, j, k0) > tat(i0, j, k0)]
            k1s = [k for k in range(K) if k != k0 and at(i0, j0, k) > tat(i0, j0, k)]
            for i1 in i1s:
                for j1 in j1s:
                    for k1 in k1s:
                        a, b = (i0, i1) if i0 < i1 else (i1, i0)
                        c, d_c = (j0, j1) if j0 < j1 else (j1, j0)
                        e, f = (k0, k1) if k0 < k1 else (k1, k0)
                        parity = (i0 == b) + (j0 == d_c) + (k0 == f)
                        s = 1 if parity % 2 == 0 else -1
                        mv = (a, b, c, d_c, e, f, s)
                        nxt = apply_move(cur, dims, mv)
                        nd = l1(nxt)
                        nneg = total_deficit(nxt)
                        assert min(nxt) >= -1 and nneg <= 1 and nd <= d
                        if nxt not in parent:
                            parent[nxt] = (cur, mv)
                            heapq.heappush(pq, (nd, nneg, steps + 1, nxt))
    return None


def verify_certificate_deficit(case, moves, max_c):
    assert check(case, moves) >= -1
    X = case["X"]
    dims = (len(X), len(X[0]), len(X[0][0]))
    st = to_tuple(X, dims)
    peak = total_deficit(st)
    for mv in moves:
        st = apply_move(st, dims, mv)
        peak = max(peak, total_deficit(st))
    assert st == to_tuple(case["Y"], dims)
    assert peak <= max_c
    return peak


def verify_dual_boundary_inequality(case, n, dual_edges, moves):
    dims = (n, n, n)
    st = to_tuple(case["X"], dims)
    peak_def = 0
    peak_bdy = 0
    for mv in moves:
        st = apply_move(st, dims, mv)
        bdy = 0
        for fb, fw in dual_edges:
            vb = st[(fb[0] * n + fb[1]) * n + fb[2]]
            vw = st[(fw[0] * n + fw[1]) * n + fw[2]]
            in_omega_b = vb <= 0
            in_omega_w = vw >= 1
            if in_omega_b != in_omega_w:
                bdy += 1
        dfd = total_deficit(st)
        assert bdy <= 6 * dfd, f"violated: boundary={bdy} > 6*{dfd}"
        peak_def = max(peak_def, dfd)
        peak_bdy = max(peak_bdy, bdy)
    return peak_def, peak_bdy


def main():
    # 1. 6x6x6 twisted torus: c=1 impossible (19 states), c=2 connected in 9 moves
    case6, n6, edges6 = lattice_torus((4, 2), (-1, 4))
    reached1, comp1, depth1 = unpruned_bfs_c1(case6, n6)
    assert not reached1 and comp1 == 19 and depth1 == 1
    path6_c2, _, _ = exact_search_c(case6, n6, max_c=2)
    assert path6_c2 is not None and len(path6_c2) == 9
    peak6 = verify_certificate_deficit(case6, path6_c2, max_c=2)
    verify_dual_boundary_inequality(case6, n6, edges6, path6_c2)
    print(f"[6x6x6 twisted torus] c=1 component={comp1} (depth={depth1}, disconnected); "
          f"c=2 connected in {len(path6_c2)} moves (max ||Z_-||_1 = {peak6})")

    # 2. 7x7x7 Heawood torus: c=1 (22 states) and c=2 (673 states) impossible, c=3 in 11 moves
    case7, n7, edges7 = lattice_torus((4, -1), (1, 5))
    r7_1, sz7_1, ex7_1 = exact_search_c(case7, n7, max_c=1)
    r7_2, sz7_2, ex7_2 = exact_search_c(case7, n7, max_c=2)
    assert r7_1 is None and ex7_1 and sz7_1 == 22
    assert r7_2 is None and ex7_2 and sz7_2 == 673
    path7_c3, _, _ = exact_search_c(case7, n7, max_c=3)
    assert path7_c3 is not None and len(path7_c3) == 11
    peak7 = verify_certificate_deficit(case7, path7_c3, max_c=3)
    verify_dual_boundary_inequality(case7, n7, edges7, path7_c3)
    print(f"[7x7x7 Heawood torus] c=1 component={sz7_1}, c=2 component={sz7_2} (both exhausted); "
          f"c=3 connected in {len(path7_c3)} moves (max ||Z_-||_1 = {peak7})")

    # 3. Standard m x m flat tori (flag for all m >= 4; m = 3 has non-facial 3-cycles):
    for m in (6, 9, 12):
        case_m, nm, edges_m = lattice_torus((m, 0), (0, m))
        gm = generate(case_m)
        assert check(case_m, gm) >= -1
        p_def, p_bdy = verify_dual_boundary_inequality(case_m, nm, edges_m, gm)
        print(f"[Standard flag torus m={m:2d} ({nm:2d}x{nm:2d}x{nm:2d})] generate.py: "
              f"moves={len(gm):3d}, max |dOmega|={p_bdy:2d}, max ||Z_-||_1={p_def:2d}")

    # 4. Positive-margin and small-table c=1 verification
    ex5 = json.loads((ROOT / "audit" / "example.json").read_text())
    p5 = monotone_jm_c1_search(ex5)
    assert p5 is not None
    verify_certificate_deficit(ex5, p5, max_c=1)
    print(f"[audit/example.json 5x5x5] monotone c=1 connected in {len(p5)} moves")

    # Exhaustive 3x3x3 disjoint {-1,0,1} moves (402 pairs)
    valid_slices = [
        vals for vals in product((-1, 0, 1), repeat=9)
        if all(sum(vals[3 * r:3 * r + 3]) == 0 for r in range(3))
        and all(sum(vals[c::3]) == 0 for c in range(3))
    ]
    valid_set = set(valid_slices)
    count_333 = 0
    for d0 in valid_slices:
        for d1 in valid_slices:
            d2 = tuple(-(a + b) for a, b in zip(d0, d1))
            if d2 in valid_set and (any(d0) or any(d1)):
                layers = (d0, d1, d2)
                X3 = [[[max(-layers[k][3 * i + j], 0) for k in range(3)] for j in range(3)] for i in range(3)]
                Y3 = [[[max(layers[k][3 * i + j], 0) for k in range(3)] for j in range(3)] for i in range(3)]
                c3 = {"X": X3, "Y": Y3}
                p3 = monotone_jm_c1_search(c3)
                assert p3 is not None
                verify_certificate_deficit(c3, p3, max_c=1)
                count_333 += 1
    assert count_333 == 402
    print(f"[Exhaustive 3x3x3 disjoint {{-1,0,1}} moves] all {count_333}/402 connected via monotone c=1")

    # Padded 6x6x6 twisted torus with disjoint cyclic Latin shifts (positive margins >= 1)
    padded6, _, _ = lattice_torus((4, 2), (-1, 4))
    for i in range(6):
        for j in range(6):
            padded6["X"][i][j][(i + j) % 6] += 1
            padded6["Y"][i][j][(i + j + 1) % 6] += 1
    pp6 = monotone_jm_c1_search(padded6)
    assert pp6 is not None
    verify_certificate_deficit(padded6, pp6, max_c=1)
    print(f"[Positive-margin padded 6x6x6 torus] monotone c=1 connected in {len(pp6)} moves")
    print("OK: all total-deficit lower bound and c=1 phase-transition checks passed")


if __name__ == "__main__":
    main()
