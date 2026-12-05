#!/usr/bin/env python3
"""Exact rational periodic-cluster certificate construction and Lean rendering.

Adapted from the research snapshot recorded in provenance/source-manifest.json.
Verification uses fractions.Fraction; candidate rationalization uses rounding.
The generated Lean checker independently verifies all certificate inequalities.
"""

from __future__ import annotations

import json
import math
import time
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path


def round_to_den(x: float | Fraction, den: int) -> Fraction:
    return Fraction(round(float(x) * den), den)


def ceil_to_den(x: Fraction, den: int) -> Fraction:
    num = (x.numerator * den + x.denominator - 1) // x.denominator
    return Fraction(num, den)


def dot2(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> Fraction:
    return a[0] * b[0] + a[1] * b[1]


def det2(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> Fraction:
    return a[0] * b[1] - a[1] * b[0]


def norm_sq2(a: tuple[Fraction, Fraction]) -> Fraction:
    return a[0] * a[0] + a[1] * a[1]


def dist_sq2(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> Fraction:
    return (a[0] - b[0]) * (a[0] - b[0]) + (a[1] - b[1]) * (a[1] - b[1])


def sub2(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] - b[0], a[1] - b[1])


def add2(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] + b[0], a[1] + b[1])


def mat_mul(
    c1: tuple[Fraction, Fraction],
    c2: tuple[Fraction, Fraction],
    s1: int | Fraction,
    s2: int | Fraction,
) -> tuple[Fraction, Fraction]:
    return (s1 * c1[0] + s2 * c2[0], s1 * c1[1] + s2 * c2[1])


def solve_2x2(
    a1: tuple[Fraction, Fraction],
    a2: tuple[Fraction, Fraction],
    target: tuple[Fraction, Fraction],
) -> tuple[Fraction, Fraction] | None:
    d = det2(a1, a2)
    if d == 0:
        return None
    l1 = det2(target, a2) / d
    l2 = det2(a1, target) / d
    return (l1, l2)


def clip_halfplane_exact(
    poly: list[tuple[Fraction, Fraction]],
    a: tuple[Fraction, Fraction],
    b: Fraction,
) -> list[tuple[Fraction, Fraction]]:
    """Exact rational Sutherland-Hodgman clip of CCW polygon against a . z <= b."""
    n = len(poly)
    if n < 3:
        return []
    vals = [dot2(a, p) - b for p in poly]
    if all(v <= 0 for v in vals):
        return poly
    if all(v >= 0 for v in vals):
        return []

    out: list[tuple[Fraction, Fraction]] = []
    for i in range(n):
        p0 = poly[i]
        p1 = poly[(i + 1) % n]
        v0 = vals[i]
        v1 = vals[(i + 1) % n]
        in0 = v0 <= 0
        in1 = v1 <= 0
        if in0 and in1:
            out.append(p1)
        elif in0 and not in1:
            if v0 < 0:
                t = (-v0) / (v1 - v0)
                out.append((p0[0] + t * (p1[0] - p0[0]), p0[1] + t * (p1[1] - p0[1])))
        elif not in0 and in1:
            t = (-v0) / (v1 - v0)
            out.append((p0[0] + t * (p1[0] - p0[0]), p0[1] + t * (p1[1] - p0[1])))
            if v1 < 0:
                out.append(p1)

    cleaned: list[tuple[Fraction, Fraction]] = []
    for pt in out:
        if not cleaned or pt != cleaned[-1]:
            cleaned.append(pt)
    if len(cleaned) >= 2 and cleaned[0] == cleaned[-1]:
        cleaned.pop()
    return cleaned if len(cleaned) >= 3 else []


@dataclass
class Bisector:
    cand: tuple[int, int, int]
    a: tuple[Fraction, Fraction]
    b: Fraction


@dataclass
class EdgeData:
    v: tuple[Fraction, Fraction]
    farkas: list[tuple[tuple[int, int, int], Fraction]]


@dataclass
class CellData:
    origin: tuple[Fraction, Fraction]
    edges: list[EdgeData]


@dataclass
class SepData:
    i: int
    j: int
    t1: int
    t2: int
    n: tuple[Fraction, Fraction]
    l_val: Fraction
    u_val: Fraction
    farkas_i: list[tuple[int, Fraction]]
    farkas_j: list[tuple[int, Fraction]]


@dataclass
class ClusterMetaData:
    cluster_id: int
    shift1: int
    shift2: int


@dataclass
class ClusterCertData:
    name: str
    k: int
    d_sq_by_color: list[Fraction]
    b_span_sq_by_color: list[Fraction]
    c1: tuple[Fraction, Fraction]
    c2: tuple[Fraction, Fraction]
    sites: list[tuple[tuple[Fraction, Fraction], Fraction, int]]
    cluster_meta: list[ClusterMetaData]
    r_nbr: int
    r_inner: int
    r_box: int
    r_gap: int
    lambda_min: Fraction
    b_corner_sq: Fraction
    c0_bound: Fraction
    d_inner_sq: Fraction
    cells: list[CellData]
    seps: list[SepData]


def exact_laguerre_cell(
    i: int,
    c1: tuple[Fraction, Fraction],
    c2: tuple[Fraction, Fraction],
    sites: list[tuple[tuple[Fraction, Fraction], Fraction, int]],
    r_nbr: int,
) -> tuple[list[tuple[Fraction, Fraction]], list[Bisector], list[Bisector]]:
    pi, wi, _ = sites[i]
    ni = norm_sq2(pi) - wi
    bisectors: list[Bisector] = []
    for j, (pj, wj, _) in enumerate(sites):
        for s1 in range(-r_nbr, r_nbr + 1):
            for s2 in range(-r_nbr, r_nbr + 1):
                if j == i and s1 == 0 and s2 == 0:
                    continue
                qjs = add2(pj, mat_mul(c1, c2, s1, s2))
                a = (2 * (qjs[0] - pi[0]), 2 * (qjs[1] - pi[1]))
                b = (norm_sq2(qjs) - wj) - ni
                bisectors.append(Bisector((j, s1, s2), a, b))

    R_init = Fraction(25, 1)
    poly: list[tuple[Fraction, Fraction]] = [
        (pi[0] - R_init, pi[1] - R_init),
        (pi[0] + R_init, pi[1] - R_init),
        (pi[0] + R_init, pi[1] + R_init),
        (pi[0] - R_init, pi[1] + R_init),
    ]
    for bs in bisectors:
        poly = clip_halfplane_exact(poly, bs.a, bs.b)
        if not poly:
            raise ValueError(f"Empty Laguerre cell for site {i}")

    m = len(poly)
    edge_bis: list[Bisector] = []
    for t in range(m):
        v0 = poly[t]
        v1 = poly[(t + 1) % m]
        a_edge = (v1[1] - v0[1], -(v1[0] - v0[0]))
        matches = []
        for bs in bisectors:
            if dot2(bs.a, v0) == bs.b and dot2(bs.a, v1) == bs.b and dot2(bs.a, a_edge) > 0:
                matches.append(bs)
        if not matches:
            raise ValueError(f"No matching bisector for edge {t} of site {i}")
        edge_bis.append(matches[0])
    return poly, edge_bis, bisectors


def snap_outer_vertices(
    poly: list[tuple[Fraction, Fraction]],
    edge_bis: list[Bisector],
    v_den: int,
    search_rad: int = 12,
) -> list[tuple[Fraction, Fraction]]:
    m = len(poly)
    snapped: list[tuple[Fraction, Fraction]] = []
    for t in range(m):
        v = poly[t]
        b_prev = edge_bis[(t - 1) % m]
        b_cur = edge_bis[t]
        cx = round(float(v[0]) * v_den)
        cy = round(float(v[1]) * v_den)
        best_pt: tuple[Fraction, Fraction] | None = None
        best_dist: Fraction | None = None
        for dx in range(-search_rad, search_rad + 1):
            for dy in range(-search_rad, search_rad + 1):
                cand = (Fraction(cx + dx, v_den), Fraction(cy + dy, v_den))
                if dot2(b_prev.a, cand) >= b_prev.b and dot2(b_cur.a, cand) >= b_cur.b:
                    d2 = dist_sq2(cand, v)
                    if best_dist is None or d2 < best_dist:
                        best_dist = d2
                        best_pt = cand
        if best_pt is None:
            raise ValueError(f"Could not find outer grid vertex near {v} with v_den={v_den}")
        snapped.append(best_pt)
    return snapped


def solve_farkas_2d_exact(
    hps: list[tuple[tuple[Fraction, Fraction], Fraction]],
    target_a: tuple[Fraction, Fraction],
    target_b: Fraction,
    preferred_indices: list[int] | None = None,
) -> list[tuple[int, Fraction]]:
    k = len(hps)
    best_rhs: Fraction | None = None
    best_sol: list[tuple[int, Fraction]] | None = None

    for idx, (a, b) in enumerate(hps):
        if a[0] != 0:
            lam = target_a[0] / a[0]
            if lam >= 0 and lam * a[1] == target_a[1]:
                rhs = lam * b
                if rhs <= target_b and (best_rhs is None or rhs < best_rhs):
                    best_rhs = rhs
                    best_sol = [(idx, lam)]
        elif a[1] != 0:
            lam = target_a[1] / a[1]
            if lam >= 0 and lam * a[0] == target_a[0]:
                rhs = lam * b
                if rhs <= target_b and (best_rhs is None or rhs < best_rhs):
                    best_rhs = rhs
                    best_sol = [(idx, lam)]

    if best_sol is not None:
        return best_sol

    pair_order: list[tuple[int, int]] = []
    seen: set[tuple[int, int]] = set()
    if preferred_indices:
        for p in range(len(preferred_indices)):
            for q in range(p + 1, len(preferred_indices)):
                i1, i2 = sorted((preferred_indices[p], preferred_indices[q]))
                if (i1, i2) not in seen:
                    seen.add((i1, i2))
                    pair_order.append((i1, i2))
    for i1 in range(k):
        for i2 in range(i1 + 1, k):
            if (i1, i2) not in seen:
                pair_order.append((i1, i2))

    for i1, i2 in pair_order:
        a1, b1 = hps[i1]
        a2, b2 = hps[i2]
        sol = solve_2x2(a1, a2, target_a)
        if sol is None:
            continue
        l1, l2 = sol
        if l1 >= 0 and l2 >= 0:
            rhs = l1 * b1 + l2 * b2
            if rhs <= target_b:
                if best_rhs is None or rhs < best_rhs:
                    best_rhs = rhs
                    terms: list[tuple[int, Fraction]] = []
                    if l1 > 0:
                        terms.append((i1, l1))
                    if l2 > 0:
                        terms.append((i2, l2))
                    if not terms:
                        terms = [(i1, Fraction(0))]
                    best_sol = terms

    if best_sol is None:
        raise ValueError(f"No 2-term Farkas solution for target_a={target_a}, target_b={target_b}")
    return best_sol


def closest_points_convex_polygons_float(
    p: list[tuple[Fraction, Fraction]],
    q: list[tuple[Fraction, Fraction]],
) -> tuple[float, tuple[float, float], tuple[float, float]]:
    pf = [(float(a), float(b)) for a, b in p]
    qf = [(float(a), float(b)) for a, b in q]

    def point_to_seg(pt: tuple[float, float], a: tuple[float, float], b: tuple[float, float]) -> tuple[float, tuple[float, float]]:
        abx, aby = b[0] - a[0], b[1] - a[1]
        ab2 = abx * abx + aby * aby
        if ab2 < 1e-24:
            return math.hypot(pt[0] - a[0], pt[1] - a[1]), a
        t = ((pt[0] - a[0]) * abx + (pt[1] - a[1]) * aby) / ab2
        t = max(0.0, min(1.0, t))
        proj = (a[0] + t * abx, a[1] + t * aby)
        return math.hypot(pt[0] - proj[0], pt[1] - proj[1]), proj

    best_d = float("inf")
    best_pair = ((0.0, 0.0), (0.0, 0.0))
    for v in pf:
        for t in range(len(qf)):
            d, proj = point_to_seg(v, qf[t], qf[(t + 1) % len(qf)])
            if d < best_d:
                best_d = d
                best_pair = (v, proj)
    for w in qf:
        for t in range(len(pf)):
            d, proj = point_to_seg(w, pf[t], pf[(t + 1) % len(pf)])
            if d < best_d:
                best_d = d
                best_pair = (proj, w)
    return best_d, best_pair[0], best_pair[1]


def direction_candidates_fast(
    dx: float,
    dy: float,
    hps_i: list[tuple[tuple[Fraction, Fraction], Fraction]],
    hps_j: list[tuple[tuple[Fraction, Fraction], Fraction]],
    is_roomy: bool,
) -> list[tuple[Fraction, Fraction]]:
    """
    Generate separating integer directions `(nx, ny)` sorted so the best compact
    direction (preferring 1-term edge normals on roomy pairs, or tightly aligned
    continued-fraction / small-coord directions on tight pairs) is tried first.
    """
    norm = math.hypot(dx, dy)
    if norm < 1e-18:
        return [(Fraction(1), Fraction(0)), (Fraction(0), Fraction(1))]
    ux, uy = dx / norm, dy / norm

    seen: set[tuple[int, int]] = set()
    edge_cands: list[tuple[int, int]] = []
    if is_roomy:
        for a, _ in hps_i:
            lcm_d = math.lcm(a[0].denominator, a[1].denominator)
            nx, ny = int(a[0] * lcm_d), int(a[1] * lcm_d)
            if nx == 0 and ny == 0:
                continue
            g = math.gcd(abs(nx), abs(ny))
            nx //= g
            ny //= g
            if (nx * ux + ny * uy) / math.hypot(nx, ny) > 0.35 and (nx, ny) not in seen:
                seen.add((nx, ny))
                edge_cands.append((nx, ny))
        for a, _ in hps_j:
            lcm_d = math.lcm(a[0].denominator, a[1].denominator)
            nx, ny = -int(a[0] * lcm_d), -int(a[1] * lcm_d)
            if nx == 0 and ny == 0:
                continue
            g = math.gcd(abs(nx), abs(ny))
            nx //= g
            ny //= g
            if (nx * ux + ny * uy) / math.hypot(nx, ny) > 0.35 and (nx, ny) not in seen:
                seen.add((nx, ny))
                edge_cands.append((nx, ny))
        edge_cands.sort(key=lambda v: -(v[0] * ux + v[1] * uy) / math.hypot(v[0], v[1]))

    grid_cands: list[tuple[int, int]] = []
    scales = (2, 4, 8, 16) if is_roomy else (8, 16, 32, 64, 128)
    for scale in scales:
        bx, by = round(ux * scale), round(uy * scale)
        for ox in range(-2, 3):
            for oy in range(-2, 3):
                nx, ny = bx + ox, by + oy
                if nx == 0 and ny == 0:
                    continue
                g = math.gcd(abs(nx), abs(ny))
                nx //= g
                ny //= g
                if (nx, ny) not in seen:
                    seen.add((nx, ny))
                    grid_cands.append((nx, ny))

    for mc in ((16, 32) if is_roomy else (16, 32, 64, 128, 256)):
        if abs(ux) > 1e-12:
            f = Fraction(uy / ux).limit_denominator(mc)
            sx = 1 if ux >= 0 else -1
            v = (sx * f.denominator, sx * f.numerator)
            if v not in seen:
                seen.add(v)
                grid_cands.append(v)
        if abs(uy) > 1e-12:
            f = Fraction(ux / uy).limit_denominator(mc)
            sy = 1 if uy >= 0 else -1
            v = (sy * f.numerator, sy * f.denominator)
            if v not in seen:
                seen.add(v)
                grid_cands.append(v)

    grid_cands.sort(key=lambda v: -(v[0] * ux + v[1] * uy) / math.hypot(v[0], v[1]))

    if is_roomy:
        ordered = edge_cands + grid_cands[:16]
    else:
        ordered = grid_cands[:32] + edge_cands
    return [(Fraction(nx), Fraction(ny)) for nx, ny in ordered]


def build_cluster_cert_data(
    name: str,
    k: int,
    d_sq_by_color: list[Fraction],
    c1: tuple[Fraction, Fraction],
    c2: tuple[Fraction, Fraction],
    sites: list[tuple[tuple[Fraction, Fraction], Fraction, int]],
    cluster_meta: list[ClusterMetaData],
    r_nbr: int,
    v_den: int,
    r_gap: int | None = None,
) -> tuple[ClusterCertData, dict[str, float]]:
    M = len(sites)

    # 1. Gram matrix & lambda_min
    g00 = norm_sq2(c1)
    g01 = dot2(c1, c2)
    g11 = norm_sq2(c2)
    tr = float(g00 + g11)
    det_g = float(g00 * g11 - g01 * g01)
    eig_min = 0.5 * (tr - math.sqrt(max(0.0, tr * tr - 4.0 * det_g)))
    lam_den = 100
    lam_num = int(math.floor(eig_min * lam_den)) - 1
    while True:
        lambda_min = Fraction(lam_num, lam_den)
        if (
            lambda_min > 0
            and lambda_min < g00
            and g01 * g01 <= (g00 - lambda_min) * (g11 - lambda_min)
        ):
            break
        lam_num -= 1

    # 2. Corner & inner box bounds
    corners = [(Fraction(0), Fraction(0)), c1, c2, add2(c1, c2)]
    p0, w0, _ = sites[0]
    c0_exact = max(dist_sq2(c, p0) - w0 for c in corners)
    c0_bound = ceil_to_den(c0_exact, 100)
    b_corner_exact = max(dist_sq2(c, p) for c in corners for (p, _, _) in sites)
    b_corner_sq = ceil_to_den(b_corner_exact, 100)
    d_inner_exact = max(c0_bound + w for (_, w, _) in sites)
    d_inner_sq = max(Fraction(0), ceil_to_den(d_inner_exact, 100))

    r_inner = 1
    while True:
        u_in = lambda_min * ((r_inner + 1) ** 2)
        if (b_corner_sq + d_inner_sq < u_in) and (
            4 * b_corner_sq * d_inner_sq < (u_in - b_corner_sq - d_inner_sq) ** 2
        ):
            break
        r_inner += 1
    r_box = r_inner + r_nbr

    # 3. Build each outer-snapped Laguerre cell and its exact 2-term edge Farkas certs
    cells: list[CellData] = []
    cell_edge_hps: list[list[tuple[tuple[Fraction, Fraction], Fraction]]] = []
    max_edge_farkas_den = 1

    for i in range(M):
        poly_exact, edge_bis, all_bis = exact_laguerre_cell(i, c1, c2, sites, r_nbr)
        snapped = snap_outer_vertices(poly_exact, edge_bis, v_den, search_rad=12)
        m = len(snapped)

        sum_x = sum(v[0] for v in snapped)
        sum_y = sum(v[1] for v in snapped)
        origin = (sum_x / m, sum_y / m)

        for t in range(m):
            v0 = sub2(snapped[t], origin)
            v1 = sub2(snapped[(t + 1) % m], origin)
            if det2(v0, v1) <= 0:
                raise ValueError(f"Non-CCW edge {t} in cell {i}")

        all_hps = [(bs.a, bs.b) for bs in all_bis]
        cand_to_idx = {bs.cand: idx for idx, bs in enumerate(all_bis)}
        edges: list[EdgeData] = []
        hps_i: list[tuple[tuple[Fraction, Fraction], Fraction]] = []
        for t in range(m):
            v0 = snapped[t]
            v1 = snapped[(t + 1) % m]
            a_edge = (v1[1] - v0[1], -(v1[0] - v0[0]))
            b_edge = dot2(a_edge, v0)
            hps_i.append((a_edge, b_edge))

            pref = [
                cand_to_idx[edge_bis[(t - 1) % m].cand],
                cand_to_idx[edge_bis[t].cand],
                cand_to_idx[edge_bis[(t + 1) % m].cand],
            ]
            sol_terms = solve_farkas_2d_exact(all_hps, a_edge, b_edge, preferred_indices=pref)
            farkas_list = [(all_bis[idx].cand, lam) for idx, lam in sol_terms]
            for _, lam in farkas_list:
                max_edge_farkas_den = max(max_edge_farkas_den, lam.denominator)
            edges.append(EdgeData(v=v0, farkas=farkas_list))

        cells.append(CellData(origin=origin, edges=edges))
        cell_edge_hps.append(hps_i)

    # 4. Within-cluster diameter check (exact shifted vertices & origins)
    max_diam_sq_ratio = 0.0
    diam_margin_min = float("inf")
    shifted_pts_all: list[list[tuple[Fraction, Fraction]]] = []
    for i in range(M):
        pts = [cells[i].origin] + [e.v for e in cells[i].edges]
        cm = cluster_meta[i]
        if cm.shift1 == 0 and cm.shift2 == 0:
            shifted_pts_all.append(pts)
        else:
            sh = mat_mul(c1, c2, cm.shift1, cm.shift2)
            shifted_pts_all.append([add2(pt, sh) for pt in pts])

    for i in range(M):
        ci_col = sites[i][2]
        ci_cid = cluster_meta[i].cluster_id
        d_sq = d_sq_by_color[ci_col]
        d_euc = math.sqrt(float(d_sq))
        for j in range(i, M):
            if sites[j][2] != ci_col or cluster_meta[j].cluster_id != ci_cid:
                continue
            for a in shifted_pts_all[i]:
                for b in shifted_pts_all[j]:
                    dsq = dist_sq2(a, b)
                    if dsq >= d_sq:
                        raise ValueError(
                            f"Cluster diameter violation for ({i},{j}) color={ci_col} cid={ci_cid}: "
                            f"{math.sqrt(float(dsq)):.6f} >= {d_euc:.6f}"
                        )
                    max_diam_sq_ratio = max(max_diam_sq_ratio, float(dsq / d_sq))
                    diam_margin_min = min(diam_margin_min, d_euc - math.sqrt(float(dsq)))

    # 5. Same-color unshifted span bounds & r_gap
    b_span_exact = [Fraction(0) for _ in range(k)]
    for i in range(M):
        ci_col = sites[i][2]
        pts_i = [cells[i].origin] + [e.v for e in cells[i].edges]
        for j in range(i, M):
            if sites[j][2] != ci_col:
                continue
            pts_j = [cells[j].origin] + [e.v for e in cells[j].edges]
            for a in pts_i:
                for b in pts_j:
                    d2 = dist_sq2(a, b)
                    if d2 > b_span_exact[ci_col]:
                        b_span_exact[ci_col] = d2
    b_span_sq_by_color = [ceil_to_den(b, 100) for b in b_span_exact]

    if r_gap is None:
        r_gap = 1
        while True:
            u_gap = lambda_min * ((r_gap + 1) ** 2)
            ok = True
            for c in range(k):
                b_sq = b_span_sq_by_color[c]
                d_sq = d_sq_by_color[c]
                if not (b_sq + d_sq < u_gap and 4 * b_sq * d_sq < (u_gap - b_sq - d_sq) ** 2):
                    ok = False
                    break
            if ok:
                break
            r_gap += 1
    else:
        u_gap = lambda_min * ((r_gap + 1) ** 2)
        for c in range(k):
            b_sq = b_span_sq_by_color[c]
            d_sq = d_sq_by_color[c]
            if not (b_sq + d_sq < u_gap and 4 * b_sq * d_sq < (u_gap - b_sq - d_sq) ** 2):
                raise ValueError(f"Specified r_gap={r_gap} too small for color {c}")

    # 6. Separating hyperplane Farkas certificates for requiredClusterPairs
    shifts = [(a - r_gap, b - r_gap) for a in range(2 * r_gap + 1) for b in range(2 * r_gap + 1)]
    seps: list[SepData] = []
    max_sep_farkas_den = 1
    one_term_sides = 0

    for i in range(M):
        vi = [e.v for e in cells[i].edges]
        hps_i = cell_edge_hps[i]
        col_i = sites[i][2]
        mi = cluster_meta[i]
        d_sq = d_sq_by_color[col_i]
        d_euc = math.sqrt(float(d_sq))
        for j in range(i, M):
            if sites[j][2] != col_i:
                continue
            vj = [e.v for e in cells[j].edges]
            hps_j = cell_edge_hps[j]
            mj = cluster_meta[j]
            for t1, t2 in shifts:
                if i == j and (t1 < 0 or (t1 == 0 and t2 <= 0)):
                    continue
                if mi.cluster_id == mj.cluster_id and t1 == mj.shift1 - mi.shift1 and t2 == mj.shift2 - mi.shift2:
                    continue

                at_vec = mat_mul(c1, c2, t1, t2)
                vj_shift = [add2(v, at_vec) for v in vj]

                dist_f, pt_p, pt_q = closest_points_convex_polygons_float(vi, vj_shift)
                dx, dy = pt_q[0] - pt_p[0], pt_q[1] - pt_p[1]
                is_roomy = dist_f > 1.03 * d_euc
                dir_cands = direction_candidates_fast(dx, dy, hps_i, hps_j, is_roomy=is_roomy)

                best_sep: SepData | None = None
                best_ratio = 0.0
                for n in dir_cands:
                    l_exact = max(dot2(n, v) for v in vi)
                    u_exact = min(dot2(n, v) for v in vj_shift)
                    if l_exact >= u_exact:
                        continue
                    delta = u_exact - l_exact
                    n_sq = norm_sq2(n)
                    if d_sq * n_sq >= delta * delta:
                        continue

                    fi = solve_farkas_2d_exact(hps_i, n, l_exact)
                    l_val = sum((lam * hps_i[idx][1] for idx, lam in fi), Fraction(0))
                    rhs_j_exact = dot2(n, at_vec) - u_exact
                    fj = solve_farkas_2d_exact(hps_j, (-n[0], -n[1]), rhs_j_exact)
                    rhs_j_val = sum((lam * hps_j[idx][1] for idx, lam in fj), Fraction(0))
                    u_val = dot2(n, at_vec) - rhs_j_val

                    if l_val < u_val and d_sq * n_sq < (u_val - l_val) ** 2:
                        ratio = float(((u_val - l_val) ** 2) / (d_sq * n_sq))
                        if best_sep is None or ratio > best_ratio:
                            best_ratio = ratio
                            best_sep = SepData(
                                i=i,
                                j=j,
                                t1=t1,
                                t2=t2,
                                n=n,
                                l_val=l_val,
                                u_val=u_val,
                                farkas_i=fi,
                                farkas_j=fj,
                            )
                            if is_roomy and (len(fi) == 1 or len(fj) == 1 or ratio > 1.02):
                                break
                            if not is_roomy and ratio > 1.0002:
                                break

                if best_sep is None:
                    raise ValueError(
                        f"Failed to find rational SepCert for pair {(i, j, t1, t2)} (dist_f={dist_f:.6f}, d={d_euc:.6f})"
                    )
                if len(best_sep.farkas_i) == 1:
                    one_term_sides += 1
                if len(best_sep.farkas_j) == 1:
                    one_term_sides += 1
                for _, lam in best_sep.farkas_i + best_sep.farkas_j:
                    max_sep_farkas_den = max(max_sep_farkas_den, lam.denominator)
                seps.append(best_sep)

    sep_margin_min = min(
        float(s.u_val - s.l_val) / math.sqrt(float(norm_sq2(s.n)))
        - math.sqrt(float(d_sq_by_color[sites[s.i][2]]))
        for s in seps
    )
    far_lhs = min(
        math.sqrt(float(lambda_min)) * (r_gap + 1)
        - math.sqrt(float(b_span_sq_by_color[c]))
        - math.sqrt(float(d_sq_by_color[c]))
        for c in range(k)
    )

    cert = ClusterCertData(
        name=name,
        k=k,
        d_sq_by_color=d_sq_by_color,
        b_span_sq_by_color=b_span_sq_by_color,
        c1=c1,
        c2=c2,
        sites=sites,
        cluster_meta=cluster_meta,
        r_nbr=r_nbr,
        r_inner=r_inner,
        r_box=r_box,
        r_gap=r_gap,
        lambda_min=lambda_min,
        b_corner_sq=b_corner_sq,
        c0_bound=c0_bound,
        d_inner_sq=d_inner_sq,
        cells=cells,
        seps=seps,
    )
    verify_cluster_cert_in_python_fraction(cert)

    stats = {
        "M": M,
        "k": k,
        "r_nbr": r_nbr,
        "r_inner": r_inner,
        "r_box": r_box,
        "r_gap": r_gap,
        "n_seps": len(seps),
        "one_term_sides": one_term_sides,
        "diam_margin": diam_margin_min,
        "sep_margin": sep_margin_min,
        "far_margin": far_lhs,
        "max_edge_farkas_den": max_edge_farkas_den,
        "max_sep_farkas_den": max_sep_farkas_den,
    }
    return cert, stats


def verify_cluster_cert_in_python_fraction(cert: ClusterCertData) -> None:
    """Bit-for-bit exact Python `Fraction` mirror of Lean `verifyPeriodicClusterCert`."""
    M = len(cert.sites)
    k = cert.k
    assert k > 0 and M > 0
    assert len(cert.cells) == M
    assert len(cert.cluster_meta) == M
    assert len(cert.d_sq_by_color) == k and len(cert.b_span_sq_by_color) == k
    assert det2(cert.c1, cert.c2) != 0
    assert cert.r_inner + cert.r_nbr <= cert.r_box
    for c in range(k):
        assert cert.d_sq_by_color[c] >= 0 and cert.b_span_sq_by_color[c] >= 0
    for _, _, col in cert.sites:
        assert 0 <= col < k

    g00 = norm_sq2(cert.c1)
    g01 = dot2(cert.c1, cert.c2)
    g11 = norm_sq2(cert.c2)
    assert 0 < cert.lambda_min < g00
    assert g01 * g01 <= (g00 - cert.lambda_min) * (g11 - cert.lambda_min)

    corners = [(Fraction(0), Fraction(0)), cert.c1, cert.c2, add2(cert.c1, cert.c2)]
    p0, w0, _ = cert.sites[0]
    for c in corners:
        assert dist_sq2(c, p0) - w0 <= cert.c0_bound
        for pi, _, _ in cert.sites:
            assert dist_sq2(c, pi) <= cert.b_corner_sq
    assert cert.b_corner_sq >= 0 and cert.d_inner_sq >= 0
    for _, wi, _ in cert.sites:
        assert cert.c0_bound + wi <= cert.d_inner_sq
    u_in_sq = cert.lambda_min * ((cert.r_inner + 1) ** 2)
    assert cert.b_corner_sq + cert.d_inner_sq < u_in_sq
    assert 4 * cert.b_corner_sq * cert.d_inner_sq < (u_in_sq - cert.b_corner_sq - cert.d_inner_sq) ** 2

    edge_hps_all: list[list[tuple[tuple[Fraction, Fraction], Fraction]]] = []
    raw_pts_all: list[list[tuple[Fraction, Fraction]]] = []
    shifted_pts_all: list[list[tuple[Fraction, Fraction]]] = []

    for i in range(M):
        cell = cert.cells[i]
        m = len(cell.edges)
        assert m >= 3
        assert m * cell.origin[0] == sum(e.v[0] for e in cell.edges)
        assert m * cell.origin[1] == sum(e.v[1] for e in cell.edges)
        for t in range(m):
            v0 = cell.edges[t].v
            v1 = cell.edges[(t + 1) % m].v
            assert det2(sub2(v0, cell.origin), sub2(v1, cell.origin)) > 0

        pi, wi, _ = cert.sites[i]
        ni = norm_sq2(pi) - wi
        hps_i = []
        for t in range(m):
            v0 = cell.edges[t].v
            v1 = cell.edges[(t + 1) % m].v
            a_edge = (v1[1] - v0[1], -(v1[0] - v0[0]))
            b_edge = dot2(a_edge, v0)
            hps_i.append((a_edge, b_edge))
            sum_a = (Fraction(0), Fraction(0))
            sum_b = Fraction(0)
            for (j, s1, s2), lam in cell.edges[t].farkas:
                assert 0 <= j < M
                assert -cert.r_nbr <= s1 <= cert.r_nbr
                assert -cert.r_nbr <= s2 <= cert.r_nbr
                assert lam >= 0
                pj, wj, _ = cert.sites[j]
                qjs = add2(pj, mat_mul(cert.c1, cert.c2, s1, s2))
                a_bis = (2 * (qjs[0] - pi[0]), 2 * (qjs[1] - pi[1]))
                b_bis = (norm_sq2(qjs) - wj) - ni
                sum_a = (sum_a[0] + lam * a_bis[0], sum_a[1] + lam * a_bis[1])
                sum_b = sum_b + lam * b_bis
            assert sum_a == a_edge, f"Cell {i} edge {t} sum_a mismatch"
            assert sum_b <= b_edge, f"Cell {i} edge {t} sum_b mismatch"
        edge_hps_all.append(hps_i)

        pts = [cell.origin] + [e.v for e in cell.edges]
        raw_pts_all.append(pts)
        cm = cert.cluster_meta[i]
        if cm.shift1 == 0 and cm.shift2 == 0:
            shifted_pts_all.append(pts)
        else:
            sh = mat_mul(cert.c1, cert.c2, cm.shift1, cm.shift2)
            shifted_pts_all.append([add2(pt, sh) for pt in pts])

    # checkClusterDiam
    for i in range(M):
        col_i = cert.sites[i][2]
        cid_i = cert.cluster_meta[i].cluster_id
        d_sq = cert.d_sq_by_color[col_i]
        for j in range(i, M):
            if cert.sites[j][2] == col_i and cert.cluster_meta[j].cluster_id == cid_i:
                for a in shifted_pts_all[i]:
                    for b in shifted_pts_all[j]:
                        assert dist_sq2(a, b) < d_sq

    # checkSpansHalf
    for i in range(M):
        col_i = cert.sites[i][2]
        b_sq = cert.b_span_sq_by_color[col_i]
        for j in range(i, M):
            if cert.sites[j][2] == col_i:
                for a in raw_pts_all[i]:
                    for b in raw_pts_all[j]:
                        assert dist_sq2(a, b) <= b_sq

    u_gap_sq = cert.lambda_min * ((cert.r_gap + 1) ** 2)
    for c in range(k):
        b_sq = cert.b_span_sq_by_color[c]
        d_sq = cert.d_sq_by_color[c]
        assert b_sq + d_sq < u_gap_sq
        assert 4 * b_sq * d_sq < (u_gap_sq - b_sq - d_sq) ** 2

    req = []
    shifts = [(a - cert.r_gap, b - cert.r_gap) for a in range(2 * cert.r_gap + 1) for b in range(2 * cert.r_gap + 1)]
    for i in range(M):
        mi = cert.cluster_meta[i]
        for j in range(i, M):
            mj = cert.cluster_meta[j]
            if cert.sites[i][2] == cert.sites[j][2]:
                for t1, t2 in shifts:
                    if i == j and (t1 < 0 or (t1 == 0 and t2 <= 0)):
                        continue
                    if mi.cluster_id == mj.cluster_id and t1 == mj.shift1 - mi.shift1 and t2 == mj.shift2 - mi.shift2:
                        continue
                    req.append((i, j, t1, t2))
    assert len(req) == len(cert.seps)
    for (ri, rj, rt1, rt2), sep in zip(req, cert.seps):
        assert (sep.i, sep.j, sep.t1, sep.t2) == (ri, rj, rt1, rt2)
        d_sq = cert.d_sq_by_color[cert.sites[ri][2]]
        hps_i = edge_hps_all[ri]
        hps_j = edge_hps_all[rj]
        sum_ai = (Fraction(0), Fraction(0))
        sum_bi = Fraction(0)
        for idx, lam in sep.farkas_i:
            assert 0 <= idx < len(hps_i) and lam >= 0
            sum_ai = (sum_ai[0] + lam * hps_i[idx][0][0], sum_ai[1] + lam * hps_i[idx][0][1])
            sum_bi += lam * hps_i[idx][1]
        assert sum_ai == sep.n and sum_bi <= sep.l_val

        at_vec = mat_mul(cert.c1, cert.c2, rt1, rt2)
        rhs_j = dot2(sep.n, at_vec) - sep.u_val
        sum_aj = (Fraction(0), Fraction(0))
        sum_bj = Fraction(0)
        for idx, lam in sep.farkas_j:
            assert 0 <= idx < len(hps_j) and lam >= 0
            sum_aj = (sum_aj[0] + lam * hps_j[idx][0][0], sum_aj[1] + lam * hps_j[idx][0][1])
            sum_bj += lam * hps_j[idx][1]
        assert sum_aj == (-sep.n[0], -sep.n[1]) and sum_bj <= rhs_j
        n_sq = norm_sq2(sep.n)
        delta = sep.u_val - sep.l_val
        assert sep.l_val < sep.u_val and n_sq > 0 and d_sq * n_sq < delta * delta


def fmt_int(n: int) -> str:
    return f"({n})" if n < 0 else str(n)


def fmt_q(x: Fraction) -> str:
    return f"q {fmt_int(x.numerator)} {x.denominator}"


def fmt_q2(p: tuple[Fraction, Fraction]) -> str:
    return f"q2 {fmt_int(p[0].numerator)} {p[0].denominator} {fmt_int(p[1].numerator)} {p[1].denominator}"


def make_cluster_json_cert(
    json_path: Path,
    name: str,
    d_last_rat: Fraction,
    p_den: int,
    w_den: int,
    v_den: int,
    r_nbr: int = 2,
    r_gap: int = 2,
) -> tuple[ClusterCertData, dict[str, float]]:
    data = json.loads(json_path.read_text(encoding="utf-8"))
    k = int(data["k_colors"])
    A_raw = data["lattice_A"]
    c1 = (round_to_den(A_raw[0][0], p_den), round_to_den(A_raw[1][0], p_den))
    c2 = (round_to_den(A_raw[0][1], p_den), round_to_den(A_raw[1][1], p_den))

    active_idxs = [int(p["site_idx"]) for p in data["exact_verification"]["polygons"]]
    idx_map = {orig: new_i for new_i, orig in enumerate(active_idxs)}
    u_raw = data["u_sites"]
    w_raw = data["weights"]
    cols_raw = data["site_colors"]
    w_mean = sum(w_raw) / len(w_raw)

    sites: list[tuple[tuple[Fraction, Fraction], Fraction, int]] = []
    for orig_idx in active_idxs:
        ux = u_raw[orig_idx][0] - math.floor(u_raw[orig_idx][0])
        uy = u_raw[orig_idx][1] - math.floor(u_raw[orig_idx][1])
        px_f = float(c1[0]) * ux + float(c2[0]) * uy
        py_f = float(c1[1]) * ux + float(c2[1]) * uy
        p = (round_to_den(px_f, p_den), round_to_den(py_f, p_den))
        w = round_to_den(w_raw[orig_idx] - w_mean, w_den)
        sites.append((p, w, int(cols_raw[orig_idx])))

    cluster_meta: list[ClusterMetaData | None] = [None] * len(active_idxs)
    for cid, cl in enumerate(data["exact_verification"]["clusters"]):
        for orig_sidx, sh in zip(cl["site_indices"], cl["shifts"]):
            new_i = idx_map[int(orig_sidx)]
            cluster_meta[new_i] = ClusterMetaData(cluster_id=cid, shift1=int(sh[0]), shift2=int(sh[1]))
    assert all(cm is not None for cm in cluster_meta)
    meta_list = [cm for cm in cluster_meta if cm is not None]

    d_sq_by_color = [Fraction(1, 1) for _ in range(k - 1)] + [d_last_rat * d_last_rat]
    return build_cluster_cert_data(
        name=name,
        k=k,
        d_sq_by_color=d_sq_by_color,
        c1=c1,
        c2=c2,
        sites=sites,
        cluster_meta=meta_list,
        r_nbr=r_nbr,
        v_den=v_den,
        r_gap=r_gap,
    )


def render_cluster_cert_lean(
    cert: ClusterCertData,
    cert_name: str,
    prefix: str,
) -> str:
    lines: list[str] = []
    # Split seps per site i so every List SepCert has small length (< 512)
    m_sites = len(cert.sites)
    seps_by_site: list[list[SepCert]] = [[] for _ in range(m_sites)]
    for sep in cert.seps:
        seps_by_site[sep.i].append(sep)
    for site_i in range(m_sites):
        chunk = seps_by_site[site_i]
        lines.append(f"private def {prefix}Seps{site_i} : List SepCert := [")
        for si, sep in enumerate(chunk):
            s_comma = "," if si + 1 < len(chunk) else ""
            fi_str = ", ".join(f"({idx}, {fmt_q(lam)})" for idx, lam in sep.farkas_i)
            fj_str = ", ".join(f"({idx}, {fmt_q(lam)})" for idx, lam in sep.farkas_j)
            assert sep.n[0].denominator == 1 and sep.n[1].denominator == 1
            lines.append(
                f"  sp {sep.i} {sep.j} {fmt_int(sep.t1)} {fmt_int(sep.t2)} "
                f"{fmt_int(sep.n[0].numerator)} {fmt_int(sep.n[1].numerator)} "
                f"({fmt_q(sep.l_val)}) ({fmt_q(sep.u_val)}) [{fi_str}] [{fj_str}]{s_comma}"
            )
        lines.append("]")
        lines.append("")

    lines.append(f"private def {prefix}BaseCert : PeriodicCert where")
    lines.append(f"  k := {cert.k}")
    lines.append(f"  dSqByColor := #[" + ", ".join(fmt_q(x) for x in cert.d_sq_by_color) + "]")
    lines.append(f"  bSpanSqByColor := #[" + ", ".join(fmt_q(x) for x in cert.b_span_sq_by_color) + "]")
    lines.append(f"  matA := ⟨{fmt_q2(cert.c1)}, {fmt_q2(cert.c2)}⟩")
    lines.append("  sites := #[")
    for idx, (p, w, col) in enumerate(cert.sites):
        comma = "," if idx + 1 < len(cert.sites) else ""
        lines.append(f"    ⟨{fmt_q2(p)}, {fmt_q(w)}, {col}⟩{comma}")
    lines.append("  ]")
    lines.append(f"  rNbr := {cert.r_nbr}")
    lines.append(f"  rInner := {cert.r_inner}")
    lines.append(f"  rBox := {cert.r_box}")
    lines.append(f"  rGap := {cert.r_gap}")
    lines.append(f"  lambdaMin := {fmt_q(cert.lambda_min)}")
    lines.append(f"  bCornerSq := {fmt_q(cert.b_corner_sq)}")
    lines.append(f"  c0Bound := {fmt_q(cert.c0_bound)}")
    lines.append(f"  dInnerSq := {fmt_q(cert.d_inner_sq)}")
    lines.append("  cells := #[")
    for ci, cell in enumerate(cert.cells):
        c_comma = "," if ci + 1 < len(cert.cells) else ""
        lines.append(f"    ⟨{fmt_q2(cell.origin)}, #[")
        for ei, edge in enumerate(cell.edges):
            e_comma = "," if ei + 1 < len(cell.edges) else ""
            fk_str = ", ".join(
                f"(({c[0]}, {fmt_int(c[1])}, {fmt_int(c[2])}), {fmt_q(lam)})"
                for c, lam in edge.farkas
            )
            lines.append(f"      ⟨{fmt_q2(edge.v)}, [{fk_str}]⟩{e_comma}")
        lines.append(f"    ]⟩{c_comma}")
    lines.append("  ]")
    lines.append("  seps := []")
    lines.append("")
    lines.append(f"def {cert_name} : PeriodicClusterCert where")
    lines.append(f"  base := {prefix}BaseCert")
    lines.append("  clusterMeta := #[")
    for idx, cm in enumerate(cert.cluster_meta):
        comma = "," if idx + 1 < len(cert.cluster_meta) else ""
        lines.append(f"    ⟨{cm.cluster_id}, {fmt_int(cm.shift1)}, {fmt_int(cm.shift2)}⟩{comma}")
    lines.append("  ]")
    lines.append("  clusterSeps := #[")
    for site_i in range(m_sites):
        comma = "," if site_i + 1 < m_sites else ""
        lines.append(f"    {prefix}Seps{site_i}{comma}")
    lines.append("  ]")
    return "\n".join(lines)


def render_lean_module(
    cert: ClusterCertData,
    module_name: str,
    header_comment: str,
    cert_name: str,
    prefix: str,
    cert_thm_name: str,
    main_thm_name: str,
    max_heartbeats: int | None = None,
) -> str:
    hb_line = f"set_option maxHeartbeats {max_heartbeats} in\n" if max_heartbeats else ""
    content = f"""/-
{header_comment}
Zero `sorry`, zero custom axioms, zero `native_decide` / `Lean.ofReduceBool`.
-/

import HadwigerNelson.PeriodicClusterColoring

namespace HadwigerNelson.{module_name}

open HadwigerNelson.PeriodicColoring
open HadwigerNelson.PeriodicClusterColoring

private def q (n : Int) (d : Nat) : Q := ⟨n, d⟩
private def q2 (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) : Q2 := ⟨⟨n1, d1⟩, ⟨n2, d2⟩⟩
private def sp (i j : Nat) (t1 t2 nx ny : Int) (l u : Q)
    (fi fj : List (Nat × Q)) : SepCert :=
  ⟨i, j, t1, t2, ⟨⟨nx, 1⟩, ⟨ny, 1⟩⟩, l, u, fi, fj⟩

{render_cluster_cert_lean(cert, cert_name, prefix)}

instance : NeZero {cert_name}.base.k := ⟨by decide⟩

{hb_line}theorem {cert_thm_name} : verifyPeriodicClusterCert {cert_name} = true := by
  decide

theorem {main_thm_name} (R : Type u) [ArchOrderedField R] (x y : R × R)
    (hsame : powerColoring {cert_name}.base x = powerColoring {cert_name}.base y) :
    distSqR x y ≠ evalQ (dSqOf {cert_name}.base (powerColoring {cert_name}.base x)) :=
  periodic_cluster_coloring_valid_of_cert {cert_name} {cert_thm_name} R x y hsame

#print axioms {cert_thm_name}
#print axioms {main_thm_name}

end HadwigerNelson.{module_name}
"""
    return content
