#!/usr/bin/env python3
"""Check the exact rational bounds and incidences of a four-disk witness."""

from fractions import Fraction as Q
from itertools import combinations


A, B, RADIUS = Q(5, 13), Q(12, 13), Q(1, 100)
CENTERS = {"u": (Q(0), Q(0)), "w": (2 * A, Q(0))}
CENTER_COLORS = {"u": {1: 1, 0: 2, -1: 3}, "w": {1: 4, 0: 5, -1: 6}}
QUADRANTS = ((1, 1), (-1, 1), (-1, -1), (1, -1))


def require(condition, description):
    if not condition:
        raise ValueError(description)


def sub(left, right):
    return left[0] - right[0], left[1] - right[1]


def dot(left, right):
    return left[0] * right[0] + left[1] * right[1]


def determinant(left, right):
    return left[0] * right[1] - left[1] * right[0]


def check_center_sectors():
    normals = {side: (A, side * B) for side in (1, -1)}
    tangents = {side: (-B, side * A) for side in (1, -1)}
    require(RADIUS < 1 and min(A, B) > max(A, B) * RADIUS,
            "each arc branch has the stated coordinate signs")
    require(2 * min(A, B) > RADIUS, "no middle sector occurs on the right half-disk")
    require(2 * A > RADIUS, "the positive horizontal edge is inward for each circle")
    for side in (1, -1):
        normal, tangent = normals[side], tangents[side]
        require(dot(normal, normal) == dot(tangent, tangent) == 1 and dot(normal, tangent) == 0,
                "unit-arc orthonormal frame")
        for arc_side in (side, -side):
            coefficients = (2 * dot(normal, tangents[arc_side]),
                            dot(normal, normals[arc_side]) - 1)
            expected = (0, 0) if arc_side == side else (-4 * A * B, -2 * B**2)
            require(coefficients == expected, "arc signs in the median")
    for colors in CENTER_COLORS.values():
        require(len(set(colors.values())) == 3, "three distinct faces at each center")
    print("both centers: two Jordan unit arcs, one ray segment, persistent median zeros")


def check_intersection(side):
    point = (A, side * B)
    normals = {name: sub(point, center) for name, center in CENTERS.items()}
    require(all(dot(normal, normal) == 1 for normal in normals.values()), "two unit distances")
    require(determinant(normals["u"], normals["w"]) == side * 2 * A * B != 0,
            "transverse circle intersection")

    sector_colors = {}
    for sx, sy in QUADRANTS:
        name = "u" if sx == side * sy else "w"
        selected = normals[name]
        terms = (selected[0] * sx, selected[1] * sy)
        require(terms[0] * terms[1] > 0 and min(map(abs, terms)) >= min(A, B),
                "selected form has a uniform signed radial margin")
        sector_colors[sx, sy] = CENTER_COLORS[name][0 if terms[0] > 0 else side]

    adjacent = set()
    for quadrant, following in zip(QUADRANTS, QUADRANTS[1:] + QUADRANTS[:1], strict=True):
        left, right = sector_colors[quadrant], sector_colors[following]
        require(left != right, "adjacent open sectors differ")
        from_u = {left, right} & set(CENTER_COLORS["u"].values())
        require(len(from_u) == 1, "axis point color comes from an adjacent face")
        adjacent.add(frozenset((left, right)))

    pseudo = {CENTER_COLORS["w"][side], CENTER_COLORS["w"][0]}
    require(set(sector_colors.values()) & set(CENTER_COLORS["w"].values()) == pseudo,
            "two-element pseudo-color at the intersection")
    require(frozenset(pseudo) not in adjacent, "changing colors have no common edge")
    point_color = CENTER_COLORS["w"][side]
    require(point_color in pseudo and point_color != CENTER_COLORS["w"][0],
            "vertex color comes from an adjacent w-face")
    require(B > A * RADIUS / 2 and A > B * RADIUS / 2, "switch on both sides")
    for sign in (1, -1):
        require(sector_colors[-sign, side * sign] ==
                CENTER_COLORS["w"][0 if sign > 0 else side],
                "the unit circle reads opposite w-colors")
    print(f"p{side:+d}: proper local incidence, actual color {point_color}, "
          f"true switch {sorted(pseudo)}, no joining edge")


def check_distance_bounds():
    disk_centers = (*CENTERS.values(), (A, B), (A, -B))
    require(0 < 2 * RADIUS < 1 and 0 < 2 * A < 1 and 2 * B > 1, "disk scales")
    require(2 * RADIUS < min(2 * A, 2 * B, 1), "four disks are disjoint")
    distances_squared = sorted(dot(sub(x, y), sub(x, y))
                               for x, y in combinations(disk_centers, 2))
    require(distances_squared == sorted([(2 * A)**2, (2 * B)**2, 1, 1, 1, 1]),
            "all six disk pairs are exhausted")
    require(2 * A + 2 * RADIUS < 1 < 2 * B - 2 * RADIUS,
            "the two non-unit cross-disk pairs stay off distance one")
    margin = 2 * min(A, B) - RADIUS
    require(margin > 2 * RADIUS, "signed margin dominates the bilinear error")
    print(f"strict unit-distance exclusion on all four disks: {margin} > {2 * RADIUS}")


def main():
    check_center_sectors()
    for side in (1, -1):
        check_intersection(side)
    check_distance_bounds()
    print("FOUR_DISK_CERTIFICATE_CHECKED (exact rational bounds and incidence)")


if __name__ == "__main__":
    main()
