"""Verify the public 69-label family with exact Fraction/polynomial arithmetic.

Coordinates are reconstructed from public symbolic branches and separately
checked fixed-phase coordinates. Factor products, Sturm counts, and positive-
branch signs use independent rational arithmetic, with SymPy for coordinate
identities and rational irreducibility. No discovery code or private files are
needed. See docs/PHASE_FAMILY_69.md for the mathematical and trust boundaries.
"""
import argparse
import copy
import hashlib
import importlib.util
import itertools
import json
from collections import Counter
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "data/phase_family"
ZERO = (Q(0), Q(0))
ONE = (Q(1), Q(0))
SURD = (Q(0), Q(1))
S = sp.sqrt(3)
T = sp.Symbol("t")


def require(v, message):
    if not v:
        raise ValueError(message)


def qa(x, y):
    return x[0]+y[0], x[1]+y[1]


def qn(x):
    return -x[0], -x[1]


def qm(x, y):
    return x[0]*y[0]+3*x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def qi(x):
    d = x[0]*x[0]-3*x[1]*x[1]
    require(d != 0, "zero field denominator")
    return x[0]/d, -x[1]/d


def qs(x):
    a, b = x
    if not a:
        return (b > 0)-(b < 0)
    if not b or (a > 0) == (b > 0):
        return (a > 0)-(a < 0)
    n = a*a-3*b*b
    return ((a > 0)-(a < 0))*((n > 0)-(n < 0))


def trim(p):
    p = list(p)
    while p and p[-1] == ZERO:
        p.pop()
    return p


def pa(p, q):
    return trim([qa(p[i] if i < len(p) else ZERO, q[i] if i < len(q) else ZERO)
                 for i in range(max(len(p), len(q)))])


def pn(p):
    return [qn(v) for v in p]


def ps(p, q):
    return pa(p, pn(q))


def pm(p, q):
    if not p or not q:
        return []
    out = [ZERO]*(len(p)+len(q)-1)
    for i, v in enumerate(p):
        for j, w in enumerate(q):
            out[i+j] = qa(out[i+j], qm(v, w))
    return trim(out)


def scale(p, c):
    if isinstance(c, int) or isinstance(c, Q):
        c = (Q(c), Q(0))
    return trim([qm(v, c) for v in p])


def pd(p, q):
    require(bool(q), "polynomial division by zero")
    out = [ZERO]*max(0, len(p)-len(q)+1)
    rem = trim(p)
    inv = qi(q[-1])
    while rem and len(rem) >= len(q):
        j = len(rem)-len(q)
        c = qm(rem[-1], inv)
        out[j] = qa(out[j], c)
        rem = ps(rem, [ZERO]*j+scale(q, c))
    return trim(out), rem


def monic(p):
    return scale(p, qi(p[-1])) if p else []


def pv(p, t):
    v = ZERO
    for c in reversed(p):
        v = qa(qm(v, t), c)
    return v


def read_poly(data):
    return trim([(Q(a), Q(b)) for a, b in data])


def rational_poly(coefficients):
    return trim([(Q(c), Q(0)) for c in reversed(coefficients)])


H = [ONE, ZERO, ONE]
KAPPA = [(Q(2), Q(-1)), ZERO, (Q(2), Q(1))]
RADNUM = [SURD, ZERO, qn(SURD)]
DEN = scale(pm(KAPPA, pm(H, H)), 64)


def norm(p):
    return pm(p, [(a, -b) for a, b in p])


def elimination(f, g):
    return norm(ps(scale(pm(KAPPA, pm(f, f)), 4), pm(RADNUM, pm(g, g)))) if g else norm(f)


def load(name):
    return json.loads((DATA / name).read_text(encoding="utf-8"))


def source_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def sympy_coeff(v):
    v = sp.expand(v)
    return Q(str(v.coeff(S, 0))), Q(str(v.coeff(S, 1)))


def sympy_poly(expr):
    p = sp.Poly(sp.cancel(expr), T, extension=S)
    return trim([sympy_coeff(p.nth(i)) for i in range(p.degree()+1)]) if p else []


def original_points(geo):
    original = source_module("phase_branch_definitions", HERE / "phase_geometry.py")
    fixed_geometry = original.fixed_geometry
    core, reflected, auxiliary, _, near = fixed_geometry.geometry()
    fixed = core | reflected | auxiliary
    labels = sorted(fixed)
    require([v["label"] for v in geo["points"]] == [list(v) for v in labels], "original label identity")
    points = original.make_branches(near)
    x, y, a = original.X, original.Y, original.A
    u = x+sp.I*y
    for label in labels:
        kind, i = label[:2]
        if kind == "X":
            points[label] = original.CENTERS[i]
        elif kind in ("A", "B", "D"):
            j = label[2]
            z = original.endpoint(i, j)
            if kind == "B":
                z += u*original.DIRECTIONS[(j+1) % 6]
            if kind == "D":
                z += sum(original.CENTERS[k] for k in range(3) if k != i)-2*original.CENTERS[i]
            points[label] = z
    for vertex in geo["points"]:
        label = tuple(vertex["label"])
        z = sp.expand_complex(points[label]).expand()
        real, imag = sp.re(z).expand(), sp.im(z).expand()
        require(sp.Poly(real, a).degree() <= 1 and sp.Poly(imag, a).degree() <= 1,
                "coordinates must be linear in a")
        subs = {x: (1-T*T)/(1+T*T), y: 2*T/(1+T*T)}
        expected = [sympy_poly((4*(1+T*T)*v).subs(subs)) for v in
                    (real.coeff(a, 0), imag.coeff(a, 0), real.coeff(a, 1), imag.coeff(a, 1))]
        saved = [read_poly(v) for v in vertex["coordinate_numerators"]]
        require(saved == expected, "original symbolic branch bridge " + str(label))
        # Verify all 69 labels against the independent quartic integer coordinates.
        raw = fixed[label]
        vzero = z.subs({x: 1, y: 0, a: sp.sqrt(S/(4*(2-S)))})
        r = sp.sqrt(2*S)
        expected_zero = sum((raw[axis][0]+raw[axis][1]*S+raw[axis][2]*r+raw[axis][3]*S*r)/4
                            *(1 if axis == 0 else sp.I) for axis in (0, 1))
        require(sp.simplify(sp.expand_complex(vzero-expected_zero)) == 0,
                "fixed-phase orientation identity " + str(label))
    edges, _ = fixed_geometry.graph(fixed)
    return labels, edges


def check_coverage(pairs):
    require(len(pairs) == 2346, "complete pair count")
    for pid, ij in enumerate(itertools.combinations(range(69), 2)):
        require(pairs[pid]["pair_id"] == pid and pairs[pid]["vertices"] == list(ij),
                "unique stable pair coverage")


def check_pair(pair, points, equations):
    i, j = pair["vertices"]
    dx, dy, ex, ey = [ps(p, q) for p, q in zip(points[i], points[j])]
    c = pa(pm(dx, dx), pm(dy, dy))
    m = pa(pm(ex, ex), pm(ey, ey))
    ell = scale(pa(pm(dx, ex), pm(dy, ey)), 2)
    for target, kind in ((1, "unit"), (0, "collision")):
        f = pa(scale(pm(KAPPA, ps(c, scale(pm(H, H), 16*target))), 4), pm(RADNUM, m))
        g = scale(pm(KAPPA, ell), 4)
        eq = equations[pair[kind+"_equation"]]
        saved_f, saved_g = read_poly(eq["F"]), read_poly(eq["G"])
        scalar = tuple(Q(v) for v in pair[kind+"_scale"])
        require(f == scale(saved_f, scalar) and g == scale(saved_g, scalar),
                "independent exact squared-distance reduction at pair " + str(pair["pair_id"]))
        require(eq["identity"] == (not f and not g), "identity classification")


def geometry_check():
    geo, equations, classified = load("geometry.json"), load("equations.json"), load("classification.json")
    require(geo["construction"] == "positive-root-69-v1", "specified public construction")
    require(len(geo["points"]) == 69, "69 labelled points")
    labels, edges = original_points(geo)
    check_coverage(geo["pairs"])
    check_coverage(classified["pairs"])
    points = [[read_poly(p) for p in v["coordinate_numerators"]] for v in geo["points"]]
    for p in geo["pairs"]:
        check_pair(p, points, equations)
        i, j = p["vertices"]
        require(p["baseline_edge"] == (frozenset((labels[i], labels[j])) in edges), "baseline edge identity")
    identities = [p["pair_id"] for p in geo["pairs"] if equations[p["unit_equation"]]["identity"]]
    require(identities == [p["pair_id"] for p in geo["pairs"] if p["baseline_edge"]] and len(identities) == 201,
            "all and only 201 baseline identities")
    # Domain proof uses exact rational inequalities, not numerical square roots.
    require(qs((Q(2), Q(-1))) == 1 and qs(SURD) == 1, "2-sqrt(3)>0 and sqrt(3)>0")
    require(H == [ONE, ZERO, ONE] and KAPPA == [(Q(2), Q(-1)), ZERO, (Q(2), Q(1))], "positive denominators")
    require(qs((Q(4), Q(-2))) == 1, "circle separation 4-2sqrt(3)>0")
    # Mutations target missing/duplicated pairs and a genuine baseline edge.
    for mode in ("missing", "duplicate", "wrong_edge"):
        try:
            if mode == "missing":
                check_coverage(geo["pairs"][:-1])
            elif mode == "duplicate":
                bad = list(geo["pairs"])
                bad[1] = bad[0]
                check_coverage(bad)
            else:
                p = copy.deepcopy(geo["pairs"][identities[0]])
                p["unit_equation"] = next(e["equation_id"] for e in equations if not e["identity"])
                p["unit_scale"] = ["1", "0"]
                check_pair(p, points, equations)
        except ValueError:
            pass
        else:
            raise ValueError("negative control accepted: " + mode)
    print("PASS geometry: 69 original branches, 2346 exact reductions, 201 baseline identities, 3 mutations rejected")


def derivative(p):
    return trim([qm(v, (Q(i), Q(0))) for i, v in enumerate(p)][1:])


def sturm_sequence(p):
    sequence = [p, derivative(p)]
    while sequence[-1]:
        rem = pd(sequence[-2], sequence[-1])[1]
        if not rem:
            break
        sequence.append(pn(rem))
    return sequence


def variations(sequence, at):
    signs = [qs(pv(p, (at, Q(0)))) for p in sequence]
    signs = [v for v in signs if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def count_roots(sequence, lo, hi):
    # When endpoints are roots this counts (lo, hi], matching the Sturm limit convention.
    return variations(sequence, lo)-variations(sequence, hi)


def ia(a, b):
    return a[0]+b[0], a[1]+b[1]


def im(a, b):
    v = [x*y for x in a for y in b]
    return min(v), max(v)


def interval_sign(interval):
    if interval[0] > 0:
        return 1
    if interval[1] < 0:
        return -1
    if interval == (0, 0):
        return 0
    return None


SURD_DEN = 10**90
SURD_LOW = isqrt(3*SURD_DEN*SURD_DEN)
SURD_INTERVAL = (Q(SURD_LOW, SURD_DEN), Q(SURD_LOW+1, SURD_DEN))


def peval_interval(p, interval):
    v = (Q(0), Q(0))
    for a, b in reversed(p):
        c = ia((a, a), im((b, b), SURD_INTERVAL))
        v = ia(im(v, interval), c)
    return v


def sign_at(p, factor, interval):
    aa = pd([(v[0], Q(0)) for v in p], factor)[1]
    bb = pd([(v[1], Q(0)) for v in p], factor)[1]
    if not aa and not bb:
        return 0
    if not aa or not bb:
        part = aa or bb
        val = interval_sign(peval_interval(part, interval))
        require(val is not None, "UNKNOWN independent rational sign")
        return val
    n = pd(ps(pm(aa, aa), scale(pm(bb, bb), 3)), factor)[1]
    if not n:
        sa = interval_sign(peval_interval(aa, interval))
        sb = interval_sign(peval_interval(bb, interval))
        require(sa in (-1, 1) and sb in (-1, 1), "UNKNOWN embedding zero test")
        return 0 if sa*sb == -1 else sa
    combined = pa(aa, scale(bb, SURD))
    answer = interval_sign(peval_interval(combined, interval))
    require(answer is not None, "UNKNOWN independent surd sign")
    return answer


def root_data():
    catalog = load("factor-catalog.json")
    facts = {f["factor_id"]: rational_poly(f["coefficients"]) for f in catalog}
    roots = load("root-catalog.json")
    byid = {r["root_id"]: (facts[r["factor_id"]], tuple(Q(v) for v in r["interval"])) for r in roots}
    return catalog, facts, roots, byid


def root_catalog_check():
    catalog, facts, roots, byid = root_data()
    require(len(byid) == len(roots), "unique root identities")
    require(SURD_LOW*SURD_LOW < 3*SURD_DEN*SURD_DEN < (SURD_LOW+1)**2, "certified sqrt(3) interval")
    for i, r in enumerate(roots):
        lo, hi = byid[r["root_id"]][1]
        require(-1 < lo <= hi < 1, "true open phase domain")
        if i:
            require(Q(roots[i-1]["interval"][1]) < lo, "separated and sorted roots")
    for entry in catalog:
        p = facts[entry["factor_id"]]
        fid = "p_"+hashlib.sha256(json.dumps(entry["coefficients"], separators=(",", ":")).encode()).hexdigest()[:16]
        require(fid == entry["factor_id"], "factor identity")
        require(sp.Poly.from_list(entry["coefficients"], T, domain=sp.QQ).is_irreducible,
                "irreducible rational minimal polynomial")
        seq = sturm_sequence(p)
        boundary = [v for v in (-1, 1) if pv(p, (Q(v), Q(0))) == ZERO]
        count_open = count_roots(seq, Q(-1), Q(1))-(1 if 1 in boundary else 0)
        saved = [r for r in roots if r["factor_id"] == entry["factor_id"]]
        require(len(saved) == count_open == entry["open_domain_root_count"], "complete Sturm root coverage")
        require(count_open+len(boundary) == entry["closed_domain_sturm_count"], "closed/open endpoint counts")
        require([str(v) for v in boundary] == entry["excluded_boundary_roots"], "excluded boundary root records")
        for r in saved:
            lo, hi = (Q(v) for v in r["interval"])
            if lo == hi:
                require(pv(p, (lo, Q(0))) == ZERO, "exact rational root")
            else:
                require(pv(p, (lo, Q(0))) != ZERO and pv(p, (hi, Q(0))) != ZERO,
                        "strict isolation endpoints")
                require(count_roots(seq, lo, hi) == 1, "one and only one isolated root")
    print("PASS roots:", len(catalog), "irreducible factors,", len(roots), "disjoint Sturm-isolated candidates; boundaries excluded")


def expected_branch(f, g, factor, interval):
    sf, sg = sign_at(f, factor, interval), sign_at(g, factor, interval)
    if not g:
        return sf, sg, None, sf == 0, "F_zero" if sf == 0 else "wrong_sqrt3_embedding"
    e = ps(scale(pm(KAPPA, pm(f, f)), 4), pm(RADNUM, pm(g, g)))
    sn = sign_at(e, factor, interval)
    valid = sn == 0 and (sf == sg == 0 or sf*sg == -1)
    reason = "positive_root_back_substitution" if valid else ("wrong_sqrt3_embedding" if sn else "squaring_wrong_a_sign")
    return sf, sg, sn, valid, reason


def equation_check(start, stop):
    equations = load("equations.json")
    factorization = load("equation-factors.json")
    classes = load("equation-classification.json")
    catalog, facts, roots, byid = root_data()
    checks = 0
    for eq in equations[start:stop]:
        eid = eq["equation_id"]
        require(equations[eid] == eq and factorization[eid]["equation_id"] == eid and
                classes[eid]["equation_id"] == eid, "equation identities")
        f, g = read_poly(eq["F"]), read_poly(eq["G"])
        cl = classes[eid]
        if eq["identity"]:
            require(not f and not g and cl["status"] == "IDENTITY", "identity equation")
            continue
        elim = elimination(f, g)
        require(bool(elim), "nonzero elimination polynomial")
        product = [ONE]
        fids = []
        for fact in factorization[eid]["factors"]:
            fids.append(fact["factor_id"])
            for _ in range(fact["multiplicity"]):
                product = pm(product, facts[fact["factor_id"]])
        require(monic(product) == monic(elim), "complete exact elimination factor product")
        require(len(fids) == len(set(fids)), "no repeated factor records")
        expected_candidates = {r["root_id"] for r in roots if r["factor_id"] in fids}
        require(expected_candidates == {r["root_id"] for r in cl["candidates"]} and
                len(expected_candidates) == len(cl["candidates"]), "complete candidate back-substitution")
        valid_roots = []
        for r in cl["candidates"]:
            factor, interval = byid[r["root_id"]]
            sf, sg, sn, valid, reason = expected_branch(f, g, factor, interval)
            require((sf, sg, valid, reason) == (r["F_sign"], r["G_sign"], r["original_equation_zero"], r["reason"]),
                    "original positive-a back-substitution")
            if g:
                require(sn == r["positive_embedding_norm_sign"], "sqrt(3) embedding norm sign")
            if valid:
                valid_roots.append(r["root_id"])
            checks += 1
        require(sorted(valid_roots) == sorted(cl["roots"]), "exact equation root set")
        require(cl["status"] == ("PHASE_DEPENDENT" if valid_roots else "NEVER_ZERO"), "global root classification")
    print("PASS equations:", start, min(stop, len(equations)), "factor products and", checks, "exact branch substitutions")


def zero_at_rational(f, g, t, boundary=False):
    tt = (t, Q(0))
    fv, gv = pv(f, tt), pv(g, tt)
    if boundary:
        require(t in (-1, 1), "boundary limit only")
        return fv == ZERO
    require(-1 < t < 1, "positive-a real domain")
    if fv == gv == ZERO:
        return True
    if qs(fv)*qs(gv) != -1:
        return False
    normvalue = qa(qm(qm((Q(4), Q(0)), pv(KAPPA, tt)), qm(fv, fv)),
                   qn(qm(pv(RADNUM, tt), qm(gv, gv))))
    return normvalue == ZERO


def quotient_graph(pairs, edges, collisions):
    classes = [{i} for i in range(69)]
    for pid in collisions:
        i, j = pairs[pid]["vertices"]
        first = next(v for v in classes if i in v)
        second = next(v for v in classes if j in v)
        if first is not second:
            first.update(second)
            classes.remove(second)
    classes = sorted(sorted(v) for v in classes)
    mapping = {v: i for i, vs in enumerate(classes) for v in vs}
    collision_set = {tuple(pairs[pid]["vertices"]) for pid in collisions}
    require(collision_set == {ij for vs in classes for ij in itertools.combinations(vs, 2)},
            "complete exact collision equivalence classes")
    geometric = sorted({tuple(sorted(mapping[v] for v in pairs[pid]["vertices"])) for pid in edges})
    require(all(i != j for i, j in geometric), "no unit loop at coincident points")
    return {"geometric_vertex_count": len(classes), "geometric_edge_count": len(geometric),
            "coincident_vertex_classes": [v for v in classes if len(v) > 1],
            "geometric_edges": [list(v) for v in geometric]}


def validate_event(event, pairs, baseline, roots):
    rid = event["root_id"]
    extra = [p["pair_id"] for p in pairs if rid in p["unit_roots"]]
    collision = [p["pair_id"] for p in pairs if rid in p["collision_roots"]]
    edges = sorted(baseline+extra)
    require(extra == event["additional_unit_pair_ids"] and collision == event["collision_pair_ids"] and
            edges == event["unit_pair_ids"] and len(edges) == event["label_edge_count"],
            "complete exceptional unit and collision lists")
    original = next(r for r in roots if r["root_id"] == rid)
    require(all(event[k] == v for k, v in original.items()), "exact event algebraic phase")
    graph = quotient_graph(pairs, edges, collision)
    require(all(event[k] == v for k, v in graph.items()), "exact exceptional geometric quotient")


def tables_check():
    geo = load("geometry.json")
    data = load("classification.json")
    equations = load("equations.json")
    classes = load("equation-classification.json")
    graphs = load("phase-graphs.json")
    catalog, facts, roots, byid = root_data()
    pairs = data["pairs"]
    check_coverage(pairs)
    parsed = [(read_poly(eq["F"]), read_poly(eq["G"])) for eq in equations]
    counts = Counter()
    for p, raw in zip(pairs, geo["pairs"]):
        require(all(p[k] == v for k, v in raw.items()), "immutable per-pair equation identity")
        for name in ("unit", "collision"):
            eid = p[name+"_equation"]
            cl = classes[eid]
            status = cl["status"]
            if status == "NEVER_ZERO":
                f, g = parsed[eid]
                quot, rem = pd(f, DEN)
                status = "CONSTANT_NONZERO" if not g and not rem and len(quot) == 1 else "STRICT_NONZERO"
            require(p[name+"_classification"] == status and p[name+"_roots"] == cl.get("roots", []),
                    "exact per-pair classification")
            counts[name+":"+status] += 1
    summary = data["summary"]
    require(summary["pair_count"] == 2346 and summary["classification_counts"] == dict(counts), "summary totals")
    require(sum(v for k, v in counts.items() if k.startswith("unit:")) == 2346 and
            sum(v for k, v in counts.items() if k.startswith("collision:")) == 2346, "no missing classification")
    require(summary["unresolved"] == [], "explicit unresolved list")
    baseline = [p["pair_id"] for p in pairs if p["baseline_edge"]]
    require(summary["baseline_identity_pair_ids"] == baseline, "baseline identity mapping")
    used_roots = {rid for p in pairs for kind in ("unit", "collision") for rid in p[kind+"_roots"]}
    events = graphs["exceptional_phases"]
    require([v["root_id"] for v in events] == [r["root_id"] for r in roots if r["root_id"] in used_roots],
            "all and only genuine exceptional phases")
    require(summary["exceptional_phase_count"] == len(events), "exception count")
    for e in events:
        validate_event(e, pairs, baseline, roots)
    segments = graphs["open_segments"]
    require(len(segments) == len(events)+1 == summary["regular_segment_count"], "complete regular segmentation")
    for i, segment in enumerate(segments):
        left = events[i-1]["root_id"] if i else "-1"
        right = events[i]["root_id"] if i < len(events) else "1"
        t = Q(segment["rational_representative"])
        lo = Q(events[i-1]["interval"][1]) if i else Q(-1)
        hi = Q(events[i]["interval"][0]) if i < len(events) else Q(1)
        require(segment["left"] == left and segment["right"] == right and lo < t < hi, "ordered phase segment")
        require(segment["unit_pair_ids"] == baseline and segment["collision_pair_ids"] == [] and
                segment["geometric_vertex_count"] == 69 and segment["geometric_edge_count"] == 201,
                "constant graph on every root-free open segment")
        zeros = [zero_at_rational(f, g, t) for f, g in parsed]
        require([p["pair_id"] for p in pairs if zeros[p["unit_equation"]]] == baseline and
                not any(zeros[p["collision_equation"]] for p in pairs), "exact representative check")
    for anchor in graphs["anchors_and_boundary_limits"]:
        value = anchor["t"]
        require(value in (-1, 0, 1) and anchor["included_in_domain"] == (value == 0), "true-domain anchor")
        zeros = [zero_at_rational(f, g, Q(value), boundary=value != 0) for f, g in parsed]
        edges = [p["pair_id"] for p in pairs if zeros[p["unit_equation"]]]
        collisions = [p["pair_id"] for p in pairs if zeros[p["collision_equation"]]]
        require(edges == anchor["unit_pair_ids"] and collisions == anchor["collision_pair_ids"] and
                len(edges) == anchor["label_edge_count"], "exact zero-phase and one-sided boundary limits")
        graph = quotient_graph(pairs, edges, collisions)
        require(all(anchor[k] == v for k, v in graph.items()), "boundary quotient graph")
    # Negative scientific controls: a squaring root on the wrong positive branch,
    # a root in the wrong sqrt(3) embedding, and a real extra edge that fails at t=0.
    for reason in ("squaring_wrong_a_sign", "wrong_sqrt3_embedding"):
        eid, candidate = next((cl["equation_id"], r) for cl in classes for r in cl["candidates"] if r["reason"] == reason)
        f, g = parsed[eid]
        fac, interval = byid[candidate["root_id"]]
        sf, sg, sn, valid, actual_reason = expected_branch(f, g, fac, interval)
        require(not valid and actual_reason == reason, "exact spurious-root negative control")
        if reason == "squaring_wrong_a_sign":
            require(sn == 0 and sf*sg == 1, "zero elimination norm is insufficient: a sign control")
    closest = min((e for e in events if Q(e["interval"][0]) > 0), key=lambda e: Q(e["interval"][0]))
    pid = closest["additional_unit_pair_ids"][0]
    f, g = parsed[pairs[pid]["unit_equation"]]
    fac, interval = byid[closest["root_id"]]
    require(expected_branch(f, g, fac, interval)[3] and not zero_at_rational(f, g, Q(0)),
            "fixed 201-edge table rejected by an exact in-domain extra edge")
    bad = copy.deepcopy(closest)
    bad["additional_unit_pair_ids"] = []
    try:
        validate_event(bad, pairs, baseline, roots)
    except ValueError:
        pass
    else:
        raise ValueError("negative control accepted missing exceptional edges")
    try:
        zero_at_rational(f, g, Q(1))
    except ValueError:
        pass
    else:
        raise ValueError("negative control accepted excluded open-domain endpoint")
    print("PASS tables: 2346 classifications,", len(events), "exceptional graphs,", len(segments),
          "root-free intervals, t=0 and both open boundary limits; 5 scientific/mutation controls")


def evidence_check():
    evidence = load("counterexamples.json")
    example = evidence["fixed_201_table_counterexample"]
    catalog, facts, roots, byid = root_data()
    root = next(r for r in roots if r["root_id"] == example["root_id"])
    require(root["factor_id"] == example["factor_id"] and root["interval"] == example["rational_isolating_interval"],
            "counterexample phase identity")
    cert = example["radical_in_isolator_certificate"]
    d = int(cert["sqrt_integer_denominator"])
    b3, b15 = int(cert["sqrt3_lower_numerator"]), int(cert["sqrt15_lower_numerator"])
    require(b3*b3 < 3*d*d < (b3+1)**2 and b15*b15 < 15*d*d < (b15+1)**2,
            "exact radical intervals")
    lo = (Q(4)-Q(b15+1, d))/(Q(7)+4*Q(b3+1, d))
    hi = (Q(4)-Q(b15, d))/(Q(7)+4*Q(b3, d))
    require([str(lo), str(hi)] == cert["t_rational_bounds"] and
            Q(root["interval"][0]) < lo < hi < Q(root["interval"][1]), "closed-form root identified")
    require(16-15 == 1 and qm((Q(7), Q(4)), (Q(7), Q(-4))) == ONE,
            "quadratic identity for (4-sqrt(15))/(7+4sqrt(3))")
    geo, classified, equations = load("geometry.json"), load("classification.json"), load("equations.json")
    points = [[read_poly(p) for p in v["coordinate_numerators"]] for v in geo["points"]]
    expected = [(Q(7), Q(-4)), (Q(-8), Q(0)), (Q(7), Q(4))]
    require(monic(norm(expected)) == monic(facts[root["factor_id"]]), "minimal polynomial of direct D-pair equation")
    require(example["closed_form_t"] == "(4-sqrt(15))/(7+4*sqrt(3))", "specified closed form")
    require(len(example["additional_edges"]) == 3, "three explicit extra edges")
    for edge in example["additional_edges"]:
        p = classified["pairs"][edge["pair_id"]]
        require([geo["points"][v]["label"] for v in p["vertices"]] == edge["labels"], "counterexample labels")
        eq = equations[p["unit_equation"]]
        f, g = read_poly(eq["F"]), read_poly(eq["G"])
        require(expected_branch(f, g, *byid[root["root_id"]])[3] and not zero_at_rational(f, g, Q(0)),
                "true extra edge and exact t=0 negative")
    first = example["additional_edges"][0]
    i, j = classified["pairs"][first["pair_id"]]["vertices"]
    dx, dy, ex, ey = [ps(p, q) for p, q in zip(points[i], points[j])]
    require(not ex and not ey, "direct counterexample does not use auxiliary square roots")
    raw = ps(pa(pm(dx, dx), pm(dy, dy)), scale(pm(H, H), 16))
    require(raw == scale(pm(H, expected), 16), "direct equation |D02-D15|^2-1=7-4sqrt(3)x-4y")
    classes = load("equation-classification.json")
    for negative in evidence["exact_spurious_root_negative_controls"]:
        saved = negative["candidate_check"]
        eq = equations[negative["equation_id"]]
        f, g = read_poly(eq["F"]), read_poly(eq["G"])
        answer = expected_branch(f, g, *byid[negative["root_id"]])
        require(not answer[3] and answer[4] == saved["reason"], "exact documented false-root rejection")
    table = load("phase-table.json")
    graphs = load("phase-graphs.json")["exceptional_phases"]
    fbyid = {v["factor_id"]: v for v in catalog}
    require(len(table) == len(graphs), "phase table coverage")
    for row, graph in zip(table, graphs):
        require(row["root_id"] == graph["root_id"] and row["rational_isolating_interval"] == graph["interval"] and
                row["minimal_polynomial_coefficients"] == fbyid[graph["factor_id"]]["coefficients"], "exact phase table")
        for k in ("label_edge_count", "geometric_vertex_count", "geometric_edge_count"):
            require(row[k] == graph[k], "phase table graph counts")
        require(row["additional_label_unit_pairs"] == len(graph["additional_unit_pair_ids"]) and
                row["collision_pair_count"] == len(graph["collision_pair_ids"]), "phase table pair counts")
    print("PASS evidence: radical in-domain counterexample, three extra D-D edges, t=0 negative, false-root controls, 24 exact phase rows")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("stage", choices=("geometry", "roots", "equations", "tables", "evidence", "all"))
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int, default=355)
    args = parser.parse_args()
    if args.stage == "geometry":
        geometry_check()
    elif args.stage == "roots":
        root_catalog_check()
    elif args.stage == "equations":
        equation_check(args.start, args.stop)
    elif args.stage == "tables":
        tables_check()
    elif args.stage == "evidence":
        evidence_check()
    else:
        geometry_check()
        root_catalog_check()
        equation_check(0, 355)
        tables_check()
        evidence_check()


if __name__ == "__main__":
    main()
