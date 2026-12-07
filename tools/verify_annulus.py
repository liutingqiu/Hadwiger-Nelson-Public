#!/usr/bin/env python3
"""Verify a four-chromatic unit-distance graph inside an open annulus.

All inputs are public files. Geometry uses integer multiquadratic arithmetic
and rational outward bounds; the UNSAT check uses the release's RUP checker.
"""

from collections import Counter
from fractions import Fraction
import gzip
import hashlib
from itertools import combinations
import json
from math import isqrt, prod
from pathlib import Path

from verify_finite import read_cnf, require, square, unit_distance, verify_lrat

ROOT = Path(__file__).resolve().parents[1]
RADICALS = [3, 5, 7, 11]


def root_bounds(number):
    scale = 10**12
    lower = isqrt(number * scale**2)
    upper = lower if lower**2 == number * scale**2 else lower + 1
    return Fraction(lower, scale), Fraction(upper, scale)


def field_bounds():
    return [
        root_bounds(prod(r for bit, r in enumerate(RADICALS) if mask & (1 << bit)))
        for mask in range(16)
    ]


def interval(number, bounds):
    coefficients, denominator = number
    lower = upper = Fraction(0)
    for coefficient, (a, b) in zip(coefficients, bounds, strict=True):
        x, y = coefficient * a, coefficient * b
        lower += min(x, y)
        upper += max(x, y)
    return lower / denominator, upper / denominator


def rational_point(x, y):
    return [([value.numerator] + [0] * 15, value.denominator) for value in (Fraction(x), Fraction(y))]


def squared_distance(p, q):
    numerators, denominators = [], []
    for (a, da), (b, db) in zip(p, q, strict=True):
        numerators.append(square([x * db - y * da for x, y in zip(a, b, strict=True)], RADICALS))
        denominators.append((da * db)**2)
    dx, dy = denominators
    return [a * dy + b * dx for a, b in zip(*numerators, strict=True)], dx * dy


def check_radii(points, center, width, disk_radius, bounds):
    require(0 < disk_radius < width < 1, "Invalid annulus or disk radius")
    inner = (1 - width + disk_radius)**2
    outer = (1 + width - disk_radius)**2
    for point in points:
        lower, upper = interval(squared_distance(point, center), bounds)
        require(inner < lower and upper < outer, "Sampling disk leaves the open annulus")


def squared_difference(a, b):
    lower, upper = a[0] - b[1], a[1] - b[0]
    return Fraction(0) if lower <= 0 <= upper else min(lower**2, upper**2)


def check_disk_separation(points, radius, bounds):
    boxes = sorted(tuple(interval(coordinate, bounds) for coordinate in point) for point in points)
    diameter = 2 * radius
    for index, (x, y) in enumerate(boxes):
        for next_x, next_y in boxes[index + 1:]:
            if next_x[0] - x[1] > diameter:
                break
            lower = squared_difference(x, next_x) + squared_difference(y, next_y)
            require(lower > diameter**2, "Sampling disks overlap or cannot be separated")


def check_three_color_encoding(variables, clauses, vertex_count, edges):
    require(variables == 3 * vertex_count, "Incorrect three-color variable count")
    expected = Counter(tuple(3 * v + color for color in (1, 2, 3)) for v in range(vertex_count))
    for u, v in edges:
        for color in (1, 2, 3):
            expected[tuple(sorted((-3 * u - color, -3 * v - color)))] += 1
    actual = Counter(tuple(sorted(clause)) for clause in clauses)
    require(actual == expected, "CNF differs from the unpinned three-color graph encoding")


def main():
    directory = ROOT / "data" / "finite"
    selection_path = directory / "annulus_714.json"
    selection_bytes = selection_path.read_bytes()
    selection = json.loads(selection_bytes)
    require(selection["graph"] == "data/finite/graph_1614.json", "Unexpected graph input")
    graph_bytes = (ROOT / selection["graph"]).read_bytes()
    require(hashlib.sha256(graph_bytes).hexdigest() == selection["graph_sha256"], "Graph digest mismatch")
    graph = json.loads(graph_bytes)
    require(graph["radicals"] == RADICALS, "Unexpected radical basis")
    selected = selection["vertices"]
    require(all(type(v) is int and 0 <= v < len(graph["points"]) for v in selected), "Invalid vertex index")
    require(selected == sorted(set(selected)) and len(selected) == 714, "Invalid vertex selection")
    points = [graph["points"][v] for v in selected]
    for point in points:
        require(len(point) == 2, "Malformed geometric point")
        for coefficients, denominator in point:
            require(len(coefficients) == 16 and all(type(c) is int for c in coefficients), "Malformed coefficients")
            require(type(denominator) is int and denominator > 0, "Invalid denominator")
    canonical = {
        tuple(Fraction(c, denominator) for coefficients, denominator in point for c in coefficients)
        for point in points
    }
    require(len(canonical) == len(points), "Repeated geometric vertex")

    edges = [(i, j) for i, j in combinations(range(len(points)), 2) if unit_distance(points[i], points[j], RADICALS)]
    require(len(edges) == 1779, "Unexpected exact unit-edge count")
    index = {original: local for local, original in enumerate(selected)}
    stored_edges = {
        tuple(sorted((index[u], index[v]))) for u, v in graph["edges"] if u in index and v in index
    }
    require(set(edges) == stored_edges, "Source edge list differs from all exact unit pairs")

    width, radius = Fraction(selection["open_half_width"]), Fraction(selection["sampling_disk_radius"])
    require(width == Fraction(403, 1000) and radius == Fraction(1, 2500), "Unexpected geometric parameters")
    require(selection["center"] == ["-1/16", "-1/8"], "Unexpected annulus center")
    center = rational_point(*selection["center"])
    bounds = field_bounds()
    check_radii(points, center, width, radius, bounds)
    check_disk_separation(points, radius, bounds)

    witness = json.loads((directory / "annulus_714_k4_witness.json").read_bytes())
    require(witness["vertex_selection_sha256"] == hashlib.sha256(selection_bytes).hexdigest(), "Color witness selection mismatch")
    colors = witness["colors"]
    require(witness["color_count"] == 4 and len(colors) == len(points), "Invalid four-color witness size")
    require(all(type(c) is int and 0 <= c < 4 for c in colors), "Invalid color label")
    require(all(colors[u] != colors[v] for u, v in edges), "Monochromatic unit edge")

    variables, clauses = read_cnf(directory / "annulus_714_k3.cnf.gz")
    check_three_color_encoding(variables, clauses, len(points), edges)
    with gzip.open(directory / "annulus_714_k3.lrat.gz", "rt", encoding="ascii") as stream:
        proof = verify_lrat(clauses, stream)
    print(json.dumps({
        "vertices": len(points), "pairs_checked": len(points) * (len(points) - 1) // 2,
        "edges": len(edges), "exact_unit_pairs": "pass", "four_color_witness": "pass",
        "three_color_unsat": "pass", "annulus_open_half_width": str(width),
        "disjoint_sampling_disks": len(points), "sampling_disk_radius": str(radius),
        "cnf_variables": variables, "cnf_clauses": len(clauses), **proof,
    }))


if __name__ == "__main__":
    main()
