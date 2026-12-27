"""Hermetic pure-stdlib exact computation for KGeodeticTuran.

Uses only the Python standard library and the local value emitter for fast,
deterministic finite-range verification.
"""

# Standard Library
from collections import deque
from fractions import Fraction
import math

# First Party
from ouropen_emit import Emitter


def build_adj_list(n: int, edges: list[tuple[int, int]]) -> list[list[int]]:
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
    return adj


def is_k_geodetic(n: int, adj: list[list[int]], k: int) -> bool:
    """Exact BFS/DP walk count: every (u, v) has <= 1 walk of length <= k."""
    for start in range(n):
        seen = [0] * n
        seen[start] = 1
        frontier = {start: 1}
        for _ in range(k):
            nxt: dict[int, int] = {}
            for u, cnt in frontier.items():
                for v in adj[u]:
                    nxt[v] = nxt.get(v, 0) + cnt
                    if seen[v] + nxt[v] > 1:
                        return False
            for v, cnt in nxt.items():
                seen[v] += cnt
            frontier = nxt
            if not frontier:
                break
    return True


def is_strongly_connected(n: int, adj: list[list[int]]) -> bool:
    def reachable(graph: list[list[int]]) -> int:
        vis = [False] * n
        vis[0] = True
        q = deque([0])
        cnt = 1
        while q:
            u = q.popleft()
            for v in graph[u]:
                if not vis[v]:
                    vis[v] = True
                    cnt += 1
                    q.append(v)
        return cnt

    if reachable(adj) != n:
        return False
    rev: list[list[int]] = [[] for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            rev[v].append(u)
    return reachable(rev) == n


def rev_adj(n: int, adj: list[list[int]]) -> list[list[int]]:
    rev: list[list[int]] = [[] for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            rev[v].append(u)
    return rev


def check_iso_map(n: int, adj1: list[list[int]], adj2: list[list[int]], perm: list[int]) -> bool:
    """Verify that perm : V1 -> V2 is a directed isomorphism."""
    if len(perm) != n or len(set(perm)) != n:
        return False
    sets2 = [set(adj2[u]) for u in range(n)]
    m1 = sum(len(x) for x in adj1)
    m2 = sum(len(x) for x in adj2)
    if m1 != m2:
        return False
    for u in range(n):
        pu = perm[u]
        for v in adj1[u]:
            if perm[v] not in sets2[pu]:
                return False
    return True


def wl_signature(n: int, adj: list[list[int]], rounds: int = 3) -> tuple:
    """Canonical cross-graph directed neighborhood signature (no per-graph relabeling)."""
    rev = rev_adj(n, adj)
    colors: list = [(len(rev[u]), len(adj[u])) for u in range(n)]
    for _ in range(rounds):
        nxt = []
        for u in range(n):
            out_sig = tuple(sorted(colors[v] for v in adj[u]))
            in_sig = tuple(sorted(colors[v] for v in rev[u]))
            nxt.append((colors[u], out_sig, in_sig))
        colors = nxt
    return tuple(sorted(colors))


def f_size(r: int, s: int, k: int) -> int:
    return r * r + (k - 2) * r + 2 * s


def threshold_constants(k: int) -> dict[str, int]:
    t_val = 2 * k * k + 3 * k
    a0 = t_val * t_val
    m1 = k * (1 + k * (k - 1) // 2) * a0
    j1 = (12 * k - 7) * m1
    d0 = (2 * k + 1) * (k + 1) * j1
    lhs = Fraction(d0) + Fraction(5, 2) * (k * d0) ** 2 + 2
    denom = k ** 22
    ratio_ceil = math.ceil(lhs / denom)
    return {
        'a0': a0,
        'm1': m1,
        'j1': j1,
        'd0': d0,
        'ratio_ceil': ratio_ceil,
        'lhs_lt_rhs': int(lhs < Fraction(10 ** 5) * denom),
    }


def verify_theorem1_inequalities(k_max: int) -> int:
    checked = 0
    for k in range(2, k_max + 1):
        a_val = k - 1
        b_val = k + 1
        c_val = k * (k - 1)
        p_val = a_val * a_val + b_val * b_val * c_val
        q_val = 2 * a_val * b_val
        r1 = 2 * (k ** 4) - 4
        assert r1 > p_val and (r1 - p_val) ** 2 > q_val * q_val * c_val

        rhs_k = 2 * k * k + k - 1
        assert rhs_k > 0 and 4 * b_val * b_val * c_val < rhs_k * rhs_k

        t_val = 2 * k * k + 3 * k
        lhs_rem = t_val * t_val - 5 - 2 * t_val * a_val
        assert lhs_rem > 0 and lhs_rem * lhs_rem > (2 * t_val * b_val) ** 2 * c_val

        consts = threshold_constants(k)
        assert consts['lhs_lt_rhs'] == 1

        if k >= 5:
            rhs_13 = 13 * k * k - 10 * a_val
            assert rhs_13 > 0 and (10 * b_val) ** 2 * c_val < rhs_13 * rhs_13
            assert Fraction(2 * k * k + 3 * k, k * k) <= Fraction(13, 5)
            assert Fraction(1 + k * (k - 1) // 2, k * k) <= Fraction(1, 2)
            assert Fraction((2 * k + 1) * (k + 1), k * k) <= Fraction(66, 25)
        checked += 1
    return checked


def build_g_lower(r: int, s: int, k: int) -> tuple[int, list[list[int]]]:
    n = k * r + s
    edges: list[tuple[int, int]] = []
    starts, ends = [], []
    cur = 0
    for i in range(r):
        length = k + 1 if i < s else k
        starts.append(cur)
        for j in range(length - 1):
            edges.append((cur + j, cur + j + 1))
        ends.append(cur + length - 1)
        cur += length
    for i in range(r):
        for j in range(r):
            if i != j or i < s:
                edges.append((ends[i], starts[j]))
    return n, build_adj_list(n, edges)


def verify_lower_bounds() -> int:
    count = 0
    for k in range(2, 11):
        for r in range(2, 11):
            for s in range(0, min(r, k - 1) + 1):
                n, adj = build_g_lower(r, s, k)
                assert sum(len(x) for x in adj) == f_size(r, s, k)
                assert is_k_geodetic(n, adj, k)
                assert is_strongly_connected(n, adj)
                count += 1
    return count


def build_b(k: int, r: int, t: int) -> tuple[int, list[list[int]]]:
    n = k * r + 1
    edges: list[tuple[int, int]] = []

    def v(i: int, j: int) -> int:
        return j if i == 0 else (k + 1 + (i - 1) * k + j)

    for j in range(k):
        edges.append((v(0, j), v(0, j + 1)))
    edges.append((v(0, k), v(0, 0)))
    for i in range(1, r):
        for j in range(k - 1):
            edges.append((v(i, j), v(i, j + 1)))
    for i in range(1, r):
        for j in range(1, r):
            if i != j:
                edges.append((v(i, k - 1), v(j, 0)))
    for i in range(1, r):
        edges.append((v(i, k - 1), v(0, 0)))
    for j in range(1, r):
        src = v(0, k - 1) if j <= t else v(0, k)
        edges.append((src, v(j, 0)))
    return n, build_adj_list(n, edges)


def build_c(k: int, r: int) -> tuple[int, list[list[int]]]:
    n = k * r + 1
    edges: list[tuple[int, int]] = []

    def v(i: int, j: int) -> int:
        return j if i == 0 else (k + 1 + (i - 1) * k + j)

    for j in range(k):
        edges.append((v(0, j), v(0, j + 1)))
    edges.append((v(0, k), v(0, 0)))
    for i in range(1, r):
        for j in range(k - 1):
            edges.append((v(i, j), v(i, j + 1)))
    for i in range(1, r):
        for j in range(1, r):
            if i != j:
                edges.append((v(i, k - 1), v(j, 0)))
    for i in range(1, r):
        dst = v(0, 1) if i == 1 else v(0, 0)
        edges.append((v(i, k - 1), dst))
    for j in range(1, r):
        src = v(0, k - 1) if j == 1 else v(0, k)
        edges.append((src, v(j, 0)))
    return n, build_adj_list(n, edges)


def build_d(k: int, r: int) -> tuple[int, list[list[int]]]:
    n = k * r + 1
    w = n - 1
    edges: list[tuple[int, int]] = []

    def v(i: int, j: int) -> int:
        return i * k + j

    for i in range(r):
        for j in range(k - 1):
            edges.append((v(i, j), v(i, j + 1)))
    for i in range(r):
        for j in range(r):
            if i != j and not ({i, j} == {0, 1}):
                edges.append((v(i, k - 1), v(j, 0)))
    for i in (0, 1):
        edges.append((v(i, k - 1), w))
        edges.append((w, v(i, 0)))
    return n, build_adj_list(n, edges)


def build_a_general(k: int, r: int) -> tuple[int, list[list[int]]]:
    n = k * r + 1
    w = n - 1
    edges: list[tuple[int, int]] = []

    def v(i: int, j: int) -> int:
        return i * k + j

    for i in range(r):
        for j in range(k - 1):
            edges.append((v(i, j), v(i, j + 1)))
    for i in range(r):
        for j in range(r):
            if i != j:
                edges.append((v(i, k - 1), v(j, 0)))
    edges.append((v(0, k - 2), w))
    edges.append((w, v(1, 1)))
    return n, build_adj_list(n, edges)


def self_converse_perm(name: str, k: int, r: int) -> list[int]:
    """Explicit arc-reversing isomorphism from Section 6."""
    n = k * r + 1
    perm = [0] * n
    if name in ('B_0', 'C'):
        def v(i: int, j: int) -> int:
            return j if i == 0 else (k + 1 + (i - 1) * k + j)

        for j in range(k + 1):
            perm[v(0, j)] = v(0, k - j)
        for i in range(1, r):
            for j in range(k):
                perm[v(i, j)] = v(i, k - 1 - j)
        return perm
    if name == f'B_{r - 1}':
        def v(i: int, j: int) -> int:
            return j if i == 0 else (k + 1 + (i - 1) * k + j)

        for j in range(k):
            perm[v(0, j)] = v(0, k - 1 - j)
        perm[v(0, k)] = v(0, k)
        for i in range(1, r):
            for j in range(k):
                perm[v(i, j)] = v(i, k - 1 - j)
        return perm
    if name == 'D':
        for i in range(r):
            for j in range(k):
                perm[i * k + j] = i * k + (k - 1 - j)
        perm[n - 1] = n - 1
        return perm
    if name == 'A2':
        perm[0], perm[1] = 3, 2
        perm[2], perm[3] = 1, 0
        for i in range(2, r):
            perm[2 * i] = 2 * i + 1
            perm[2 * i + 1] = 2 * i
        perm[n - 1] = n - 1
        return perm
    raise ValueError(f'Unknown self-converse model: {name}')


def proved_invariant(n: int, adj: list[list[int]], r: int) -> tuple:
    assert r >= 4
    rev = rev_adj(n, adj)
    degs = {u: (len(rev[u]), len(adj[u])) for u in range(n)}
    has_in_r = [u for u, (di, _) in degs.items() if di == r]
    has_out_r = [u for u, (_, do) in degs.items() if do == r]
    if has_in_r and has_out_r:
        return ('B_end', has_in_r[0] in adj[has_out_r[0]])
    if has_in_r and not has_out_r:
        special = [
            u for u in range(n)
            if len(adj[u]) >= 2 and len(rev[u]) == 1 and len(adj[rev[u][0]]) >= 2
        ]
        assert len(special) == 1
        return ('B_mid', len(adj[special[0]]))
    if has_out_r and not has_in_r:
        special = [
            u for u in range(n)
            if len(rev[u]) >= 2 and len(adj[u]) == 1 and len(rev[adj[u][0]]) >= 2
        ]
        assert len(special) == 1
        return ('B_prime_mid', len(rev[special[0]]))
    if any(di == r - 1 and do == 2 for di, do in degs.values()):
        return ('A2',)
    deg22 = [u for u, (di, do) in degs.items() if di == 2 and do == 2]
    if not deg22:
        return ('C_k>=3',)
    assert len(deg22) == 1
    pred_degs = tuple(sorted(degs[p] for p in rev[deg22[0]]))
    return ('deg22', pred_degs)


def verify_theorem2() -> tuple[int, int, int, int, int]:
    k3_graphs = 0
    k2_graphs = 0
    inv_checked = 0

    for k in range(3, 8):
        for r in range(3, 8):
            m_exp = f_size(r, 1, k)
            family: list[tuple[str, int, list[list[int]]]] = []
            for t in range(r):
                n, adj = build_b(k, r, t)
                family.append((f'B_{t}', n, adj))
                if 1 <= t <= r - 2:
                    family.append((f'Bp_{t}', n, rev_adj(n, adj)))
            n, adj_c = build_c(k, r)
            family.append(('C', n, adj_c))
            n, adj_d = build_d(k, r)
            family.append(('D', n, adj_d))
            assert len(family) == 2 * r

            wl_seen = set()
            invs = set()
            for name, n, adj in family:
                assert sum(len(x) for x in adj) == m_exp
                assert is_k_geodetic(n, adj, k)
                assert is_strongly_connected(n, adj)
                if name in ('B_0', f'B_{r - 1}', 'C', 'D'):
                    perm = self_converse_perm(name, k, r)
                    assert check_iso_map(n, adj, rev_adj(n, adj), perm)
                sig = wl_signature(n, adj)
                assert sig not in wl_seen
                wl_seen.add(sig)
                if r >= 4:
                    inv = proved_invariant(n, adj, r)
                    assert inv not in invs
                    invs.add(inv)
                    inv_checked += 1
                k3_graphs += 1

    for r in range(4, 9):
        k = 2
        m_exp = f_size(r, 1, k)
        family = []
        for t in range(r):
            n, adj = build_b(k, r, t)
            family.append((f'B_{t}', n, adj))
            if 1 <= t <= r - 2:
                family.append((f'Bp_{t}', n, rev_adj(n, adj)))
        n, adj_c = build_c(k, r)
        family.append(('C', n, adj_c))
        n, adj_d = build_d(k, r)
        family.append(('D', n, adj_d))
        n, adj_a = build_a_general(2, r)
        family.append(('A2', n, adj_a))
        assert len(family) == 2 * r + 1

        wl_seen = set()
        invs = set()
        for name, n, adj in family:
            assert sum(len(x) for x in adj) == m_exp
            assert is_k_geodetic(n, adj, k)
            assert is_strongly_connected(n, adj)
            if name in ('B_0', f'B_{r - 1}', 'C', 'D', 'A2'):
                perm = self_converse_perm(name, k, r)
                assert check_iso_map(n, adj, rev_adj(n, adj), perm)
            sig = wl_signature(n, adj)
            assert sig not in wl_seen
            wl_seen.add(sig)
            inv = proved_invariant(n, adj, r)
            assert inv not in invs
            invs.add(inv)
            inv_checked += 1
            k2_graphs += 1

    collision_count = 0
    for k in range(3, 11):
        n, adj = build_a_general(k, 4)
        w = 4 * k
        u_start, u_end = k - 2, k - 1
        v_start, v_target = k, k + 1
        assert w in adj[u_start] and v_target in adj[w]
        assert u_end in adj[u_start] and v_start in adj[u_end] and v_target in adj[v_start]
        assert is_k_geodetic(n, adj, 2)
        assert not is_k_geodetic(n, adj, 3)
        assert not is_k_geodetic(n, adj, k)
        collision_count += 1

    case2_checked = 0
    for k_is_2 in (False, True):
        for a1 in (0, 1):
            for b1 in (0, 1):
                for a0 in range(0, 13):
                    for b0 in range(0, 13):
                        a, b = a0 + a1, b0 + b1
                        if a == 0 or b == 0:
                            continue
                        for c in range(0, min(a0, b0) + 1):
                            delta2 = (
                                a + b - a * b + c
                                + (1 if k_is_2 else 0) * a1 * b1
                                - a0 * a1 - b0 * b1
                            )
                            assert delta2 <= 2
                            case2_checked += 1

    return k3_graphs, k2_graphs, inv_checked, collision_count, case2_checked


def build_h_k(k: int) -> tuple[int, list[list[int]]]:
    n = 3 * k
    edges = [(0, 3), (0, 4), (1, 3), (1, 4), (2, 5), (2, 1)]
    cur = 6
    for start, end in ((3, 5), (4, 2), (5, 0)):
        prev = start
        for _ in range(k - 2):
            edges.append((prev, cur))
            prev = cur
            cur += 1
        edges.append((prev, end))
    assert cur == n
    return n, build_adj_list(n, edges)


def has_c4_in_undirected(nodes: list[int], adj: list[list[int]]) -> bool:
    u_adj: dict[int, set[int]] = {v: set() for v in nodes}
    node_set = set(nodes)
    for u in nodes:
        for v in adj[u]:
            if v in node_set and v != u:
                u_adj[u].add(v)
                u_adj[v].add(u)
    for idx, a in enumerate(nodes):
        for b in nodes[idx + 1:]:
            common = u_adj[a] & u_adj[b]
            if len(common) >= 2:
                return True
    return False


def verify_theorem3() -> int:
    count = 0
    for k in range(3, 21):
        n, h_adj = build_h_k(k)
        _, g_adj = build_g_lower(3, 0, k)
        m_exp = 3 * k + 3
        assert sum(len(x) for x in h_adj) == m_exp == sum(len(x) for x in g_adj)
        assert is_k_geodetic(n, h_adj, k)
        assert is_strongly_connected(n, h_adj)

        p0 = list(range(6, 6 + (k - 2)))
        p1 = list(range(6 + (k - 2), 6 + 2 * (k - 2)))
        p2 = list(range(6 + 2 * (k - 2), 6 + 3 * (k - 2)))
        ham = [0, 4] + p1 + [2, 1, 3] + p0 + [5] + p2
        assert len(ham) == n and len(set(ham)) == n
        for idx in range(n):
            assert ham[(idx + 1) % n] in h_adj[ham[idx]]

        h_rev = rev_adj(n, h_adj)
        g_rev = rev_adj(n, g_adj)
        deg3_h = [v for v in range(n) if len(set(h_adj[v]) | set(h_rev[v])) == 3]
        deg3_g = [v for v in range(n) if len(set(g_adj[v]) | set(g_rev[v])) == 3]
        assert len(deg3_h) == 6 and len(deg3_g) == 6
        assert has_c4_in_undirected(deg3_h, h_adj)
        assert not has_c4_in_undirected(deg3_g, g_adj)
        count += 1
    return count


def exact_low_point_count(x: int, y: int, ell: int, k: int, dj: int) -> int:
    kj = k - 1 + dj
    return sum(
        1 for a in range(1, ell)
        if (x + a <= k - 1) and (ell - a + kj - y <= k - 1)
    )


def verify_linear_algebra() -> tuple[int, int, int]:
    sc_tuples = 0
    for k in range(2, 16):
        for s in range(0, k):
            for h in range(0, s + 1):
                for dj in range(0, s - h + 1):
                    for l1 in range(1, h + 2):
                        for l2 in range(1, h + 2):
                            if (l1 - 1) + (l2 - 1) <= h:
                                assert (k - l2) - (dj + l1 - 1) >= 0
                                sc_tuples += 1

    gadgets = 0
    for k in range(2, 11):
        for h in range(1, k):
            nonchain = [
                ((0, k - 1), (3, 0)),
                ((3, k - 1), (2, 0)),
                ((2, k - 1), (4, 0)),
                ((4, k - 1), (1, 0)),
                ((1, k - 1), (0, 0)),
                ((0, k - 1 - h), ('H', 0)),
                ((2, k - 1), ('H', 0)),
                (('H', h - 1), (1, h)),
                (('H', h - 1), (2, 0)),
            ] + [(('H', j), ('H', j + 1)) for j in range(h - 1)]
            e_cnt = len(nonchain)
            h_chain = [(('H', j), ('H', j + 1)) for j in range(h - 1)]
            routes = [
                [nonchain[0]], [nonchain[1]], [nonchain[2]],
                [nonchain[3]], [nonchain[4]],
                [((0, k - 1 - h), ('H', 0))] + h_chain + [(('H', h - 1), (1, h))],
                [((2, k - 1), ('H', 0))] + h_chain + [(('H', h - 1), (2, 0))],
                [((0, k - 1 - h), ('H', 0))] + h_chain + [(('H', h - 1), (2, 0))],
                [((2, k - 1), ('H', 0))] + h_chain + [(('H', h - 1), (1, h))],
            ]
            mat = [[Fraction(1 if arc in r else 0) for arc in nonchain] for r in routes]
            rank = 0
            m_rows, n_cols = len(mat), len(mat[0])
            for col in range(n_cols):
                piv = next((row for row in range(rank, m_rows) if mat[row][col] != 0), None)
                if piv is None:
                    continue
                mat[rank], mat[piv] = mat[piv], mat[rank]
                val = mat[rank][col]
                mat[rank] = [x / val for x in mat[rank]]
                for row in range(m_rows):
                    if row != rank and mat[row][col] != 0:
                        fac = mat[row][col]
                        mat[row] = [mat[row][c] - fac * mat[rank][c] for c in range(n_cols)]
                rank += 1
            assert rank == e_cnt - h
            gadgets += 1

    exchanges = 0
    for k in range(2, 9):
        for dj in range(0, k - 1):
            for ell1 in range(2, k + 1):
                for x1 in range(k - ell1, k):
                    for y1 in range(0, min(k, dj + ell1)):
                        lp1 = exact_low_point_count(x1, y1, ell1, k, dj)
                        assert lp1 == max(0, 2 * k - 1 - (x1 + ell1 + (k - 1 + dj) - y1))
                        if lp1 == 0:
                            continue
                        for a1 in range(1, ell1):
                            if x1 + a1 <= k - 1 and ell1 - a1 + (k - 1 + dj) - y1 <= k - 1:
                                for ell2 in range(2, k + 1):
                                    for x2 in range(k - ell2, k):
                                        for y2 in range(0, min(k, ell2)):
                                            if x2 - y2 < k + 1 - ell2:
                                                continue
                                            for a2 in range(1, ell2):
                                                if x2 + a2 >= k and ell2 - a2 + (k - 1) - y2 >= k:
                                                    lp_e1 = exact_low_point_count(x1, y2, a1 + ell2 - a2, k, 0)
                                                    lp_e2 = exact_low_point_count(x2, y1, a2 + ell1 - a1, k, dj)
                                                    assert lp_e1 < lp1 and lp_e2 < lp1
                                                    exchanges += 1
    return gadgets, exchanges, sc_tuples


def main() -> None:
    em = Emitter()
    k_max = 500
    ineq_count = verify_theorem1_inequalities(k_max)
    lb_triples = verify_lower_bounds()
    k3_g, k2_g, inv_g, coll_cnt, case2_cnt = verify_theorem2()
    hk_cnt = verify_theorem3()
    gadgets, exchanges, sc_tuples = verify_linear_algebra()

    em.emit('ineq_k_max', k_max, note='input_param: Upper k bound for exact Theorem 1 inequality verification')
    em.emit('ineq_k_count', ineq_count, note='Number of integer k values 2 <= k <= 500 verified')
    em.emit('lb_triples', lb_triples, note='Lower-bound (k, r, s) triples verified')
    em.emit('class_k3_graphs', k3_g, note='Finite n = kr + 1 listed constructions of size f(kr + 1, k) checked for 3 <= k <= 7, 3 <= r <= 7')
    em.emit('class_k2_graphs', k2_g, note='Finite n = 2r + 1 listed constructions of size r^2 + 2 checked for k = 2, 4 <= r <= 8')
    em.emit('class_total_graphs', k3_g + k2_g, note='Total finite n = kr + 1 listed constructions of size f(kr + 1, k) checked')
    em.emit('class_inv_graphs', inv_g, note='Constructions with r >= 4 verified via Section 6 distinguishing invariant')
    em.emit('collision_k_count', coll_cnt, note='Values 3 <= k <= 10 with explicit length-2 vs length-3 collision in A_{k;4}')
    em.emit('case2_tuples', case2_cnt, note='Bounded Case-2 forbidden-arc tuples verified for 0 <= a0, b0 <= 12')
    em.emit('hk_k_count', hk_cnt, note='Orders n = 3k (3 <= k <= 20) verified for H_k non-uniqueness')
    em.emit('coboundary_gadgets', gadgets, note='Coboundary rank e - h and exchange descent gadgets (2 <= k <= 10, 1 <= h < k)')
    em.emit('exchange_tuples', exchanges, note='Parametric low-point suffix-exchange tuples verified (2 <= k <= 8)')
    em.emit('sc_tuples', sc_tuples, note='Strong-connectivity position-inequality tuples verified (2 <= k <= 15)')
    for k in (2, 3, 4, 5, 6):
        c = threshold_constants(k)
        em.emit(f'a0_k{k}', c['a0'], note=f'Threshold constant A_0 at k={k}')
        em.emit(f'm1_k{k}', c['m1'], note=f'Threshold constant M_1 at k={k}')
        em.emit(f'j1_k{k}', c['j1'], note=f'Threshold constant J_1 at k={k}')
        em.emit(f'd0_k{k}', c['d0'], note=f'Threshold constant D_0 at k={k}')
        em.emit(f'ratio_ceil_k{k}', c['ratio_ceil'], note=f'Ceiling of the left side of Section 4, equation (7), divided by k^22, at k={k}')
    for k in (3, 4, 5, 6):
        em.emit(f't1_n_k{k}', 3 * k, note=f'Table 1 n = 3k order at k={k}')
        em.emit(f't1_m_k{k}', 3 * k + 3, note=f'Table 1 size 3k + 3 at k={k}')
        em.emit(f't1_int_k{k}', 3 * (k - 2), note=f'Internal path vertices 3(k-2) in H_k at k={k}')
        em.emit(f't1_tree_a0_k{k}', 2 * k + 1, note=f'Depth-k walk tree size from a_0 in H_k at k={k}')
    em.check('inequalities_2_to_500', ineq_count == 499, 'Exact integer/Fraction checks for 2 <= k <= 500')
    em.check('hk_3_to_20', hk_cnt == 18, 'H_k Hamiltonian, k-geodetic, and with a C_4 on its six degree-three vertices, G(3k, k) with none, for 3 <= k <= 20')
    em.save()


if __name__ == '__main__':
    main()
