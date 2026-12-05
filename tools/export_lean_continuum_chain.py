from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
import math
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))

from cluster_certificate import (  # noqa: E402
    CellData,
    ClusterCertData,
    ClusterMetaData,
    EdgeData,
    SepData,
    add2,
    ceil_to_den,
    closest_points_convex_polygons_float,
    det2,
    direction_candidates_fast,
    dist_sq2,
    dot2,
    exact_laguerre_cell,
    fmt_int,
    fmt_q,
    fmt_q2,
    mat_mul,
    norm_sq2,
    round_to_den,
    snap_outer_vertices,
    solve_2x2,
    solve_farkas_2d_exact,
    sub2,
    verify_cluster_cert_in_python_fraction,
)

LEAN_DIR = ROOT / "lean" / "HadwigerNelson"
TRACK_B = ROOT / "data" / "track_b"

TARGET_LO = Fraction(319, 1000)
TARGET_HI = Fraction(661, 1000)


@dataclass
class CandidateSpec:
    cert_id: str
    rel_path: str
    p_den: int
    w_den: int
    v_den: int
    r_nbr: int = 2
    r_gap: int | None = None
    hi_grid_den: int = 10000
    max_heartbeats: int = 800000


@dataclass
class IntervalCertData:
    spec: CandidateSpec
    cert: ClusterCertData
    d_lo: Fraction
    d_hi: Fraction
    d_lo_inf: Fraction
    d_hi_sup: Fraction
    stats: dict[str, float]


CANDIDATE_SPECS: list[CandidateSpec] = [
    CandidateSpec("cert_t2l_d0320", "checkpoints_v5/t2l_4p_d0.320_polygons.json", 5000, 10000, 15000, 2, 1, 10000, 600000),
    CandidateSpec("cert_t2l_d0322", "checkpoints_v5/t2l_4p_d0.322_polygons.json", 3000, 6000, 6000, 2, 1, 10000, 600000),
    CandidateSpec("cert_t2l_d0325", "checkpoints_v5/t2l_4p_d0.325_polygons.json", 3000, 6000, 6000, 2, 1, 10000, 600000),
    CandidateSpec("cert_expC_d0330", "checkpoints_v4/p2_expC_d0.330_polygons.json", 2000, 4000, 4000, 2, 1, 10000, 600000),
    CandidateSpec("cert_expC_d0335", "checkpoints_v4/p2_expC_d0.335_polygons.json", 1000, 2000, 2000, 2, 1, 10000, 600000),
    CandidateSpec("cert_expC_d0340", "checkpoints_v4/p2_expC_d0.340_polygons.json", 2000, 4000, 4000, 2, 1, 10000, 600000),
    CandidateSpec("cert_expC_d0345", "checkpoints_v4/p2_expC_d0.345_polygons.json", 2000, 4000, 4000, 2, 1, 10000, 600000),
    CandidateSpec("cert_junc16_d0352", "checkpoints_v4/p2_expC_junc16_d0.352_polygons.json", 1000, 2000, 2000, 2, 1, 10000, 600000),
    CandidateSpec("cert_bridge_d0362", "checkpoints_v5/t1_bridge_d0.362_polygons.json", 1000, 2000, 2000, 2, 1, 10000, 600000),
    CandidateSpec("cert_bridge_d0375", "checkpoints_v5/t1_bridge_d0.375_polygons.json", 1000, 2000, 2000, 2, 1, 10000, 600000),
    CandidateSpec("cert_bridge_d0400", "checkpoints_v5/t1_bridge_d0.400_polygons.json", 2000, 4000, 4000, 2, 2, 10000, 1200000),
    CandidateSpec("cert_bridge_d0425", "checkpoints_v5/t1_bridge_d0.425_polygons.json", 1000, 2000, 2000, 2, 2, 10000, 1200000),
    CandidateSpec("cert_bridge_d0440", "checkpoints_v5/t1_bridge_d0.440_polygons.json", 4000, 8000, 10000, 2, None, 10000, 1200000),
    CandidateSpec("cert_cal_d045", "checkpoints_v2/cal_pd_M12c5_d0.45_polygons.json", 1000, 2000, 2000, 2, 2, 10000, 600000),
    CandidateSpec("cert_cal_d060", "checkpoints_v2/cal_pd_M12c5_d0.60_polygons.json", 1000, 2000, 2000, 2, 2, 10000, 600000),
    CandidateSpec("cert_t2u_d06615", "checkpoints_v5/t2u_splitM22_d0.6615_polygons.json", 15000, 30000, 30000, 2, 2, 100000, 2000000),
]


def load_json_geometry(
    json_path: Path,
    p_den: int,
    w_den: int,
) -> tuple[
    int,
    tuple[Fraction, Fraction],
    tuple[Fraction, Fraction],
    list[tuple[tuple[Fraction, Fraction], Fraction, int]],
    list[ClusterMetaData],
    float,
]:
    data = json.loads(json_path.read_text(encoding="utf-8"))
    k = int(data["k_colors"])
    if k != 6:
        raise ValueError(f"{json_path}: expected k=6, got {k}")
    A_raw = data["lattice_A"]
    c1 = (round_to_den(A_raw[0][0], p_den), round_to_den(A_raw[1][0], p_den))
    c2 = (round_to_den(A_raw[0][1], p_den), round_to_den(A_raw[1][1], p_den))

    ev = data["exact_verification"]
    active_idxs = [int(p["site_idx"]) for p in ev["polygons"]]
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

    if "clusters" in ev:
        cluster_meta: list[ClusterMetaData | None] = [None] * len(active_idxs)
        for cid, cl in enumerate(ev["clusters"]):
            for orig_sidx, sh in zip(cl["site_indices"], cl["shifts"]):
                new_i = idx_map[int(orig_sidx)]
                cluster_meta[new_i] = ClusterMetaData(
                    cluster_id=cid, shift1=int(sh[0]), shift2=int(sh[1])
                )
        assert all(cm is not None for cm in cluster_meta)
        meta_list = [cm for cm in cluster_meta if cm is not None]
    else:
        meta_list = [
            ClusterMetaData(cluster_id=i, shift1=0, shift2=0)
            for i in range(len(active_idxs))
        ]

    d_hint = float(data.get("d_last", data.get("d", 0.5)))
    return k, c1, c2, sites, meta_list, d_hint


def floor_sqrt_on_grid(val_sq: Fraction, den: int) -> Fraction:
    """Largest Fraction(n, den) > 0 with (n / den)^2 < val_sq."""
    if val_sq <= 0:
        return Fraction(0)
    num = int(math.isqrt(val_sq.numerator * den * den // val_sq.denominator))
    while Fraction(num + 1, den) ** 2 < val_sq:
        num += 1
    while num > 0 and Fraction(num, den) ** 2 >= val_sq:
        num -= 1
    return Fraction(num, den)


def ceil_sqrt_on_grid(val_sq: Fraction, den: int) -> Fraction:
    """Smallest Fraction(n, den) > 0 with (n / den)^2 > val_sq."""
    if val_sq <= 0:
        return Fraction(1, den)
    num = int(math.isqrt(val_sq.numerator * den * den // val_sq.denominator))
    while num > 0 and Fraction(num - 1, den) ** 2 > val_sq:
        num -= 1
    while Fraction(num, den) ** 2 <= val_sq:
        num += 1
    return Fraction(num, den)


def solve_edge_farkas_2d_exact(
    hps: list[tuple[tuple[Fraction, Fraction], Fraction]],
    target_a: tuple[Fraction, Fraction],
    target_b: Fraction,
    preferred_indices: list[int],
) -> list[tuple[int, Fraction]]:
    """Fast exact 2-term Farkas finder for snapped cell edges using local bisectors first."""
    uniq_pref: list[int] = []
    for idx in preferred_indices:
        if idx not in uniq_pref:
            uniq_pref.append(idx)

    best_rhs: Fraction | None = None
    best_sol: list[tuple[int, Fraction]] | None = None

    for idx in uniq_pref:
        a, b = hps[idx]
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

    for p in range(len(uniq_pref)):
        for q_pos in range(p + 1, len(uniq_pref)):
            i1, i2 = uniq_pref[p], uniq_pref[q_pos]
            sol = solve_2x2(hps[i1][0], hps[i2][0], target_a)
            if sol is None:
                continue
            l1, l2 = sol
            if l1 >= 0 and l2 >= 0:
                rhs = l1 * hps[i1][1] + l2 * hps[i2][1]
                if rhs <= target_b and (best_rhs is None or rhs < best_rhs):
                    best_rhs = rhs
                    terms: list[tuple[int, Fraction]] = []
                    if l1 > 0:
                        terms.append((i1, l1))
                    if l2 > 0:
                        terms.append((i2, l2))
                    if not terms:
                        terms = [(i1, Fraction(0))]
                    best_sol = terms

    if best_sol is not None:
        return best_sol

    pref_set = set(uniq_pref)
    for i1 in uniq_pref:
        for i2 in range(len(hps)):
            if i2 in pref_set:
                continue
            sol = solve_2x2(hps[i1][0], hps[i2][0], target_a)
            if sol is None:
                continue
            l1, l2 = sol
            if l1 >= 0 and l2 >= 0 and l1 * hps[i1][1] + l2 * hps[i2][1] <= target_b:
                terms = []
                if l1 > 0:
                    terms.append((i1, l1))
                if l2 > 0:
                    terms.append((i2, l2))
                return terms if terms else [(i1, Fraction(0))]

    return solve_farkas_2d_exact(hps, target_a, target_b, preferred_indices=preferred_indices)


def build_geometry_and_bounds(spec: CandidateSpec) -> tuple[
    Fraction,
    Fraction,
    dict,
]:
    """Build cells once and compute exact rational lower/upper open-interval bounds."""
    json_path = TRACK_B / spec.rel_path
    k, c1, c2, sites, cluster_meta, d_hint = load_json_geometry(
        json_path, spec.p_den, spec.w_den
    )
    M = len(sites)

    # 1. Gram & lambda_min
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
    r_box = r_inner + spec.r_nbr

    # 3. Outer-snapped Laguerre cells & edge Farkas certs
    cells: list[CellData] = []
    cell_edge_hps: list[list[tuple[tuple[Fraction, Fraction], Fraction]]] = []
    for i in range(M):
        poly_exact, edge_bis, all_bis = exact_laguerre_cell(i, c1, c2, sites, spec.r_nbr)
        snapped = snap_outer_vertices(poly_exact, edge_bis, spec.v_den, search_rad=12)
        m = len(snapped)
        sum_x = sum(v[0] for v in snapped)
        sum_y = sum(v[1] for v in snapped)
        origin = (sum_x / m, sum_y / m)
        for t in range(m):
            v0 = sub2(snapped[t], origin)
            v1 = sub2(snapped[(t + 1) % m], origin)
            if det2(v0, v1) <= 0:
                raise ValueError(f"{spec.cert_id}: non-CCW edge {t} in cell {i}")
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
            sol_terms = solve_edge_farkas_2d_exact(all_hps, a_edge, b_edge, preferred_indices=pref)
            farkas_list = [(all_bis[idx].cand, lam) for idx, lam in sol_terms]
            edges.append(EdgeData(v=v0, farkas=farkas_list))
        cells.append(CellData(origin=origin, edges=edges))
        cell_edge_hps.append(hps_i)

    # 4. Exact within-cluster max diameter^2 for color 5 and colors 0..4
    shifted_pts_all: list[list[tuple[Fraction, Fraction]]] = []
    for i in range(M):
        pts = [cells[i].origin] + [e.v for e in cells[i].edges]
        cm = cluster_meta[i]
        if cm.shift1 == 0 and cm.shift2 == 0:
            shifted_pts_all.append(pts)
        else:
            sh = mat_mul(c1, c2, cm.shift1, cm.shift2)
            shifted_pts_all.append([add2(pt, sh) for pt in pts])

    max_diam_5_sq = Fraction(0)
    for i in range(M):
        ci_col = sites[i][2]
        ci_cid = cluster_meta[i].cluster_id
        for j in range(i, M):
            if sites[j][2] != ci_col or cluster_meta[j].cluster_id != ci_cid:
                continue
            for a in shifted_pts_all[i]:
                for b in shifted_pts_all[j]:
                    dsq = dist_sq2(a, b)
                    if ci_col == 5:
                        if dsq > max_diam_5_sq:
                            max_diam_5_sq = dsq
                    else:
                        if dsq >= Fraction(1, 1):
                            raise ValueError(
                                f"{spec.cert_id}: unit diam violation ({i},{j}) col={ci_col}: {float(dsq):.6f}"
                            )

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

    # Pick smallest valid r_gap if not forced
    r_gap = spec.r_gap
    if r_gap is None:
        r_gap = 1
        while True:
            u_gap = lambda_min * ((r_gap + 1) ** 2)
            ok = True
            for c in range(5):
                b_sq = b_span_sq_by_color[c]
                if not (b_sq + 1 < u_gap and 4 * b_sq < (u_gap - b_sq - 1) ** 2):
                    ok = False
                    break
            if ok and b_span_sq_by_color[5] + Fraction(d_hint * d_hint) < float(u_gap):
                d_est_sq = Fraction(int(round(d_hint * d_hint * 10000)), 10000)
                b5 = b_span_sq_by_color[5]
                if b5 + d_est_sq < u_gap and 4 * b5 * d_est_sq < (u_gap - b5 - d_est_sq) ** 2:
                    break
            r_gap += 1
    u_gap = lambda_min * ((r_gap + 1) ** 2)
    for c in range(5):
        b_sq = b_span_sq_by_color[c]
        if not (b_sq + 1 < u_gap and 4 * b_sq < (u_gap - b_sq - 1) ** 2):
            raise ValueError(f"{spec.cert_id}: r_gap={r_gap} fails unit color {c}")

    far_max_d5_f = math.sqrt(float(u_gap)) - math.sqrt(float(b_span_sq_by_color[5]))
    far_max_d5_sq = Fraction(int(math.floor(max(0.0, far_max_d5_f) ** 2 * 1_000_000)), 1_000_000)

    # 6. Precompute best SepCert & achievable dHi^2 per separating pair
    shifts = [(a - r_gap, b - r_gap) for a in range(2 * r_gap + 1) for b in range(2 * r_gap + 1)]
    unit_seps: list[SepData] = []
    c5_raw_pairs: list[tuple[float, int, int, int, int, tuple[float, float], tuple[float, float], tuple[Fraction, Fraction], list[tuple[Fraction, Fraction]]]] = []

    for i in range(M):
        vi = [e.v for e in cells[i].edges]
        hps_i = cell_edge_hps[i]
        col_i = sites[i][2]
        mi = cluster_meta[i]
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

                if col_i != 5:
                    is_roomy = dist_f > 1.03
                    dir_cands = direction_candidates_fast(dx, dy, hps_i, hps_j, is_roomy=is_roomy)
                    best_sep = None
                    best_ratio = 0.0
                    for n in dir_cands:
                        l_exact = max(dot2(n, v) for v in vi)
                        u_exact = min(dot2(n, v) for v in vj_shift)
                        if l_exact >= u_exact:
                            continue
                        delta = u_exact - l_exact
                        n_sq = norm_sq2(n)
                        if n_sq >= delta * delta:
                            continue
                        fi = solve_farkas_2d_exact(hps_i, n, l_exact)
                        l_val = sum((lam * hps_i[idx][1] for idx, lam in fi), Fraction(0))
                        rhs_j_exact = dot2(n, at_vec) - u_exact
                        fj = solve_farkas_2d_exact(hps_j, (-n[0], -n[1]), rhs_j_exact)
                        rhs_j_val = sum((lam * hps_j[idx][1] for idx, lam in fj), Fraction(0))
                        u_val = dot2(n, at_vec) - rhs_j_val
                        if l_val < u_val and n_sq < (u_val - l_val) ** 2:
                            ratio = float(((u_val - l_val) ** 2) / n_sq)
                            if best_sep is None or ratio > best_ratio:
                                best_ratio = ratio
                                best_sep = SepData(
                                    i=i, j=j, t1=t1, t2=t2, n=n,
                                    l_val=l_val, u_val=u_val, farkas_i=fi, farkas_j=fj,
                                )
                                if is_roomy and (len(fi) == 1 or len(fj) == 1 or ratio > 1.02):
                                    break
                                if not is_roomy and ratio > 1.0002:
                                    break
                    if best_sep is None:
                        raise ValueError(f"{spec.cert_id}: failed unit sep ({i},{j},{t1},{t2}) col={col_i}")
                    unit_seps.append(best_sep)
                else:
                    c5_raw_pairs.append((dist_f, i, j, t1, t2, pt_p, pt_q, at_vec, vj_shift))

    # Solve tightest color-5 pairs first so later roomy pairs stop after 1 Farkas check
    c5_raw_pairs.sort(key=lambda item: item[0])
    c5_pairs: list[tuple[SepData, Fraction]] = []
    c5_min_bound_sq: Fraction | None = None
    far_cap_sq = far_max_d5_sq

    for dist_f, i, j, t1, t2, pt_p, pt_q, at_vec, vj_shift in c5_raw_pairs:
        vi = [e.v for e in cells[i].edges]
        hps_i = cell_edge_hps[i]
        hps_j = cell_edge_hps[j]
        dx, dy = pt_q[0] - pt_p[0], pt_q[1] - pt_p[1]
        cap_sq = min(c5_min_bound_sq, far_cap_sq) if c5_min_bound_sq is not None else far_cap_sq

        best_sep = None
        best_bound_sq = Fraction(0)
        modes = [True, False] if (c5_min_bound_sq is not None and dist_f > 1.02 * math.sqrt(float(cap_sq))) else [False]
        for is_roomy in modes:
            dir_cands = direction_candidates_fast(dx, dy, hps_i, hps_j, is_roomy=is_roomy)
            for n in dir_cands:
                l_exact = max(dot2(n, v) for v in vi)
                u_exact = min(dot2(n, v) for v in vj_shift)
                if l_exact >= u_exact:
                    continue
                n_sq = norm_sq2(n)
                exact_bound = ((u_exact - l_exact) ** 2) / n_sq
                if best_sep is not None and exact_bound <= best_bound_sq:
                    continue
                fi = solve_farkas_2d_exact(hps_i, n, l_exact)
                l_val = sum((lam * hps_i[idx][1] for idx, lam in fi), Fraction(0))
                rhs_j_exact = dot2(n, at_vec) - u_exact
                fj = solve_farkas_2d_exact(hps_j, (-n[0], -n[1]), rhs_j_exact)
                rhs_j_val = sum((lam * hps_j[idx][1] for idx, lam in fj), Fraction(0))
                u_val = dot2(n, at_vec) - rhs_j_val
                if l_val < u_val:
                    bound_sq = ((u_val - l_val) ** 2) / n_sq
                    if bound_sq > best_bound_sq:
                        best_bound_sq = bound_sq
                        best_sep = SepData(
                            i=i, j=j, t1=t1, t2=t2, n=n,
                            l_val=l_val, u_val=u_val, farkas_i=fi, farkas_j=fj,
                        )
                        if bound_sq >= cap_sq:
                            break
                        if (not is_roomy) and c5_min_bound_sq is None and (float(bound_sq) >= 0.9999 * (dist_f ** 2)):
                            break
            if best_sep is not None and best_bound_sq >= cap_sq:
                break

        if best_sep is None or best_bound_sq <= max_diam_5_sq:
            raise ValueError(
                f"{spec.cert_id}: color-5 sep ({i},{j},{t1},{t2}) insufficient "
                f"bound={float(best_bound_sq):.6f} vs diam5={float(max_diam_5_sq):.6f}"
            )
        c5_pairs.append((best_sep, best_bound_sq))
        if c5_min_bound_sq is None or best_bound_sq < c5_min_bound_sq:
            c5_min_bound_sq = best_bound_sq

    assert c5_min_bound_sq is not None
    near_max_d5_sq = c5_min_bound_sq

    # Combine rGap check & near sep bound in exact Fraction arithmetic
    def r_gap_c5_ok(d_hi: Fraction) -> bool:
        b5 = b_span_sq_by_color[5]
        dsq = d_hi * d_hi
        return b5 + dsq < u_gap and 4 * b5 * dsq < (u_gap - b5 - dsq) ** 2

    max_sep_d_hi = floor_sqrt_on_grid(near_max_d5_sq, spec.hi_grid_den)
    while max_sep_d_hi > 0 and not r_gap_c5_ok(max_sep_d_hi):
        max_sep_d_hi -= Fraction(1, spec.hi_grid_den)

    d_lo_inf = ceil_sqrt_on_grid(max_diam_5_sq, 10000)
    if max_sep_d_hi <= d_lo_inf:
        raise ValueError(
            f"{spec.cert_id}: empty interval [{float(d_lo_inf):.6f}, {float(max_sep_d_hi):.6f}]"
        )

    # Order all seps in (i, j, t1, t2) order matching requiredClusterPairsForSite
    all_seps = sorted(unit_seps + [s for s, _ in c5_pairs], key=lambda s: (s.i, s.j, s.t1, s.t2))

    ctx = {
        "k": k,
        "c1": c1,
        "c2": c2,
        "sites": sites,
        "cluster_meta": cluster_meta,
        "r_nbr": spec.r_nbr,
        "r_inner": r_inner,
        "r_box": r_box,
        "r_gap": r_gap,
        "lambda_min": lambda_min,
        "b_corner_sq": b_corner_sq,
        "c0_bound": c0_bound,
        "d_inner_sq": d_inner_sq,
        "cells": cells,
        "seps": all_seps,
        "b_span_sq_by_color": b_span_sq_by_color,
        "shifted_pts_all": shifted_pts_all,
        "max_diam_5_sq": max_diam_5_sq,
        "near_max_d5_sq": near_max_d5_sq,
        "u_gap": u_gap,
    }
    return d_lo_inf, max_sep_d_hi, ctx


def verify_interval_cert_in_python_fraction(icert: IntervalCertData) -> None:
    """Bit-for-bit Python Fraction mirror of Lean `verifyIntervalClusterCert`."""
    cert = icert.cert
    d_lo = icert.d_lo
    d_hi = icert.d_hi

    # checkIntervalBounds
    assert d_lo > 0 and d_lo < d_hi, f"{icert.spec.cert_id}: invalid interval ({d_lo}, {d_hi})"
    assert cert.k == 6, f"{icert.spec.cert_id}: k={cert.k} != 6"
    for c in range(5):
        assert cert.d_sq_by_color[c] == Fraction(1, 1)
    assert cert.d_sq_by_color[5] == d_hi * d_hi

    # PeriodicClusterCert checks (uses d_hi^2 for across-cluster rGap & SepCert)
    verify_cluster_cert_in_python_fraction(cert)

    # checkIntervalClusterDiam (uses d_lo^2 for color 5, 1 for colors 0..4)
    M = len(cert.sites)
    shifted_pts_all: list[list[tuple[Fraction, Fraction]]] = []
    for i in range(M):
        pts = [cert.cells[i].origin] + [e.v for e in cert.cells[i].edges]
        cm = cert.cluster_meta[i]
        if cm.shift1 == 0 and cm.shift2 == 0:
            shifted_pts_all.append(pts)
        else:
            sh = mat_mul(cert.c1, cert.c2, cm.shift1, cm.shift2)
            shifted_pts_all.append([add2(pt, sh) for pt in pts])

    diam_sq_lo = d_lo * d_lo
    for i in range(M):
        col_i = cert.sites[i][2]
        cid_i = cert.cluster_meta[i].cluster_id
        diam_sq = diam_sq_lo if col_i == 5 else Fraction(1, 1)
        pts_i = shifted_pts_all[i]
        for p_idx in range(len(pts_i)):
            for q_idx in range(p_idx + 1, len(pts_i)):
                assert dist_sq2(pts_i[p_idx], pts_i[q_idx]) < diam_sq
        for j in range(i + 1, M):
            if cert.sites[j][2] == col_i and cert.cluster_meta[j].cluster_id == cid_i:
                for a in pts_i:
                    for b in shifted_pts_all[j]:
                        assert dist_sq2(a, b) < diam_sq


def select_minimal_chain(
    evaluated: list[tuple[CandidateSpec, Fraction, Fraction, dict]],
    target_lo: Fraction,
    target_hi: Fraction,
) -> list[tuple[CandidateSpec, Fraction, Fraction, dict]]:
    """Greedy optimal minimum-cardinality strictly-overlapping chain covering (target_lo, target_hi)."""
    # First interval must satisfy d_lo_inf <= target_lo (since d_lo_inf^2 > max_diam_5_sq)
    starters = [item for item in evaluated if item[1] <= target_lo]
    if not starters:
        raise RuntimeError(f"No certificate covers below target_lo={target_lo}")
    # Prefer the starter reaching highest d_hi_sup
    first = max(starters, key=lambda x: x[2])
    chosen = [first]
    used = {first[0].cert_id}
    cur_hi = first[2]

    while cur_hi <= target_hi:
        cands = [
            item for item in evaluated
            if item[0].cert_id not in used and item[1] < cur_hi and item[2] > cur_hi
        ]
        if not cands:
            raise RuntimeError(
                f"Chain stalled at cur_hi={float(cur_hi):.6f}; cannot reach target_hi={float(target_hi):.6f}"
            )
        nxt = max(cands, key=lambda x: x[2])
        chosen.append(nxt)
        used.add(nxt[0].cert_id)
        cur_hi = nxt[2]

    return chosen


def finalize_chain_certs(
    chain: list[tuple[CandidateSpec, Fraction, Fraction, dict]],
    target_lo: Fraction,
    target_hi: Fraction,
) -> list[IntervalCertData]:
    n = len(chain)
    result: list[IntervalCertData] = []
    for idx, (spec, d_lo_inf, d_hi_sup, ctx) in enumerate(chain):
        # Use clean endpoints inside (d_lo_inf, d_hi_sup)
        if idx == 0:
            # Start cleanly at exact target_lo if valid (319/1000)
            d_lo = target_lo if d_lo_inf <= target_lo else d_lo_inf
        else:
            d_lo = d_lo_inf

        if idx == n - 1:
            # Keep maximum clean reach above target_hi (e.g. 66152/100000 or 6615/10000)
            clean_top = Fraction(6615, 10000)
            d_hi = clean_top if (clean_top <= d_hi_sup and clean_top > target_hi) else d_hi_sup
        else:
            d_hi = d_hi_sup

        assert d_lo < d_hi, f"{spec.cert_id}: {d_lo} >= {d_hi}"
        d_sq_by_color = [Fraction(1, 1) for _ in range(5)] + [d_hi * d_hi]
        cert = ClusterCertData(
            name=spec.cert_id,
            k=ctx["k"],
            d_sq_by_color=d_sq_by_color,
            b_span_sq_by_color=ctx["b_span_sq_by_color"],
            c1=ctx["c1"],
            c2=ctx["c2"],
            sites=ctx["sites"],
            cluster_meta=ctx["cluster_meta"],
            r_nbr=ctx["r_nbr"],
            r_inner=ctx["r_inner"],
            r_box=ctx["r_box"],
            r_gap=ctx["r_gap"],
            lambda_min=ctx["lambda_min"],
            b_corner_sq=ctx["b_corner_sq"],
            c0_bound=ctx["c0_bound"],
            d_inner_sq=ctx["d_inner_sq"],
            cells=ctx["cells"],
            seps=ctx["seps"],
        )
        stats = {
            "M": float(len(cert.sites)),
            "r_gap": float(cert.r_gap),
            "n_seps": float(len(cert.seps)),
        }
        icert = IntervalCertData(
            spec=spec,
            cert=cert,
            d_lo=d_lo,
            d_hi=d_hi,
            d_lo_inf=d_lo_inf,
            d_hi_sup=d_hi_sup,
            stats=stats,
        )
        verify_interval_cert_in_python_fraction(icert)
        result.append(icert)

    # Verify strict overlap links
    assert result[0].d_lo <= target_lo
    assert result[-1].d_hi > target_hi
    for i in range(len(result) - 1):
        assert result[i + 1].d_lo < result[i].d_hi, (
            f"Broken overlap between {result[i].spec.cert_id} ({float(result[i].d_hi):.6f}) "
            f"and {result[i + 1].spec.cert_id} ({float(result[i + 1].d_lo):.6f})"
        )
    return result


def render_interval_cert_lean(icert: IntervalCertData, idx: int) -> str:
    cert = icert.cert
    cid = icert.spec.cert_id
    prefix = f"c{idx:02d}"
    lines: list[str] = []
    m_sites = len(cert.sites)
    seps_by_site: list[list[SepData]] = [[] for _ in range(m_sites)]
    for sep in cert.seps:
        seps_by_site[sep.i].append(sep)
    for site_i in range(m_sites):
        chunk = seps_by_site[site_i]
        lines.append(f"private def {prefix}Seps{site_i} : List SepCert := [")
        for si, sep in enumerate(chunk):
            s_comma = "," if si + 1 < len(chunk) else ""
            fi_str = ", ".join(f"({cidx}, {fmt_q(lam)})" for cidx, lam in sep.farkas_i)
            fj_str = ", ".join(f"({cidx}, {fmt_q(lam)})" for cidx, lam in sep.farkas_j)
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
    lines.append("  dSqByColor := #[" + ", ".join(fmt_q(x) for x in cert.d_sq_by_color) + "]")
    lines.append("  bSpanSqByColor := #[" + ", ".join(fmt_q(x) for x in cert.b_span_sq_by_color) + "]")
    lines.append(f"  matA := ⟨{fmt_q2(cert.c1)}, {fmt_q2(cert.c2)}⟩")
    lines.append("  sites := #[")
    for sidx, (p, w, col) in enumerate(cert.sites):
        comma = "," if sidx + 1 < len(cert.sites) else ""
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
    lines.append(f"private def {prefix}ClusterCert : PeriodicClusterCert where")
    lines.append(f"  base := {prefix}BaseCert")
    lines.append("  clusterMeta := #[")
    for sidx, cm in enumerate(cert.cluster_meta):
        comma = "," if sidx + 1 < len(cert.cluster_meta) else ""
        lines.append(f"    ⟨{cm.cluster_id}, {fmt_int(cm.shift1)}, {fmt_int(cm.shift2)}⟩{comma}")
    lines.append("  ]")
    lines.append("  clusterSeps := #[")
    for site_i in range(m_sites):
        comma = "," if site_i + 1 < m_sites else ""
        lines.append(f"    {prefix}Seps{site_i}{comma}")
    lines.append("  ]")
    lines.append("")
    lines.append(f"def {cid} : IntervalClusterCert where")
    lines.append(f"  cert := {prefix}ClusterCert")
    lines.append(f"  dLo := {fmt_q(icert.d_lo)}")
    lines.append(f"  dHi := {fmt_q(icert.d_hi)}")
    lines.append("")
    lines.append(f"set_option maxHeartbeats {icert.spec.max_heartbeats} in")
    lines.append(f"theorem {cid}_valid : verifyIntervalClusterCert {cid} = true := by decide")
    lines.append("")
    lines.append(f"def {cid}Entry : IntervalCertEntry := ⟨{cid}, {cid}_valid⟩")
    lines.append("")
    lines.append(f"#print axioms {cid}_valid")
    return "\n".join(lines)


def render_chain_module(
    module_name: str,
    entries_var: str,
    certs_with_idx: list[tuple[int, IntervalCertData]],
) -> str:
    header = [
        "/-",
        f"Auto-generated continuum interval certificates module `{module_name}`.",
        "Pure-kernel Lean 4 formalization (`zero sorry`, `zero custom axiom`, `zero native_decide`).",
        "-/",
        "",
        "import HadwigerNelson.ContinuumInterval",
        "",
        f"namespace HadwigerNelson.{module_name}",
        "",
        "open HadwigerNelson.PeriodicColoring",
        "open HadwigerNelson.PeriodicClusterColoring",
        "open HadwigerNelson.ContinuumInterval",
        "",
        "private def q (n : Int) (d : Nat) : Q := ⟨n, d⟩",
        "private def q2 (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) : Q2 := ⟨⟨n1, d1⟩, ⟨n2, d2⟩⟩",
        "private def sp (i j : Nat) (t1 t2 nx ny : Int) (l u : Q)",
        "    (fi fj : List (Nat × Q)) : SepCert :=",
        "  ⟨i, j, t1, t2, ⟨⟨nx, 1⟩, ⟨ny, 1⟩⟩, l, u, fi, fj⟩",
        "",
    ]
    blocks = [render_interval_cert_lean(icert, idx) for idx, icert in certs_with_idx]
    entry_names = ", ".join(f"{icert.spec.cert_id}Entry" for _, icert in certs_with_idx)
    footer = [
        "",
        f"def {entries_var} : List IntervalCertEntry := [{entry_names}]",
        "",
        f"end HadwigerNelson.{module_name}",
        "",
    ]
    return "\n".join(header) + "\n\n".join(blocks) + "\n".join(footer)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--split", type=int, default=9, help="Number of leading certs in ContinuumChainA")
    parser.add_argument(
        "--check",
        action="store_true",
        help="Reconstruct the two generated modules and fail if either differs from the checked-in source",
    )
    args = parser.parse_args()

    t0 = time.time()
    evaluated: list[tuple[CandidateSpec, Fraction, Fraction, dict]] = []
    for spec in CANDIDATE_SPECS:
        jpath = TRACK_B / spec.rel_path
        if not jpath.exists():
            print(f"[SKIP] missing {spec.rel_path}")
            continue
        ts = time.time()
        try:
            d_lo_inf, d_hi_sup, ctx = build_geometry_and_bounds(spec)
        except ValueError as exc:
            print(f"[SKIP] {spec.cert_id}: {exc}", flush=True)
            continue
        dt = time.time() - ts
        print(
            f"[CAND] {spec.cert_id:20s} M={len(ctx['sites']):2d} rGap={ctx['r_gap']} "
            f"seps={len(ctx['seps']):4d} iv=({float(d_lo_inf):.5f}, {float(d_hi_sup):.5f}) "
            f"({dt:.2f}s)",
            flush=True,
        )
        evaluated.append((spec, d_lo_inf, d_hi_sup, ctx))

    chain_raw = select_minimal_chain(evaluated, TARGET_LO, TARGET_HI)
    chain = finalize_chain_certs(chain_raw, TARGET_LO, TARGET_HI)

    print(f"\nSelected minimal chain of {len(chain)} overlapping IntervalClusterCerts:")
    for idx, ic in enumerate(chain):
        ov_str = "-"
        if idx + 1 < len(chain):
            ov_str = f"{float(ic.d_hi - chain[idx + 1].d_lo):.6f}"
        print(
            f"  {idx+1:2d}. {ic.spec.cert_id:20s} | ({ic.d_lo} = {float(ic.d_lo):.6f}, "
            f"{ic.d_hi} = {float(ic.d_hi):.6f}) | overlap_next={ov_str} | "
            f"M={int(ic.stats['M']):2d} rGap={int(ic.stats['r_gap'])} seps={int(ic.stats['n_seps']):4d}"
        )

    split = min(max(1, args.split), len(chain) - 1)
    indexed = list(enumerate(chain, start=1))
    chain_a = indexed[:split]
    chain_b = indexed[split:]

    rendered_a = render_chain_module("ContinuumChainA", "chainAEntries", chain_a)
    rendered_b = render_chain_module("ContinuumChainB", "chainBEntries", chain_b)
    output_a = LEAN_DIR / "ContinuumChainA.lean"
    output_b = LEAN_DIR / "ContinuumChainB.lean"
    if args.check:
        for output, rendered in ((output_a, rendered_a), (output_b, rendered_b)):
            if not output.exists() or output.read_text(encoding="utf-8") != rendered:
                raise SystemExit(f"Generated source mismatch: {output.relative_to(ROOT)}")
        print("Checked ContinuumChainA.lean and ContinuumChainB.lean: source matches.")
        action = "Checked"
    else:
        output_a.write_text(rendered_a, encoding="utf-8")
        output_b.write_text(rendered_b, encoding="utf-8")
        action = "Wrote"
    seps_a = sum(int(ic.stats["n_seps"]) for _, ic in chain_a)
    seps_b = sum(int(ic.stats["n_seps"]) for _, ic in chain_b)
    print(
        f"\n{action} ContinuumChainA.lean ({len(chain_a)} certs, {seps_a} seps) and "
        f"ContinuumChainB.lean ({len(chain_b)} certs, {seps_b} seps) in {time.time() - t0:.2f}s"
    )


if __name__ == "__main__":
    main()
