#!/usr/bin/env python3
"""Check the exact local example in docs/UNIT_ARC_BANDS.md."""

from fractions import Fraction as Q


def require(condition, message):
    if not condition:
        raise ValueError(message)


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def scale(k, a):
    return (k * a[0], k * a[1])


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def norm_sq(a):
    return dot(a, a)


def quarter_turn(a):
    return (-a[1], a[0])


def arc_coefficients(e, normal, tangent):
    # Coefficients of delta*sqrt(1-delta^2/4) and delta^2 in the threshold.
    return (2 * dot(e, tangent), dot(e, normal) - 1)


def main():
    u, w = (Q(0), Q(0)), (Q(6, 5), Q(0))
    points = ((Q(3, 5), Q(4, 5)), (Q(3, 5), -Q(4, 5)))
    require(0 < norm_sq(sub(w, u)) < 4 and points[0] != points[1],
            "Distinct transverse intersections")

    for origin, other in ((u, w), (w, u)):
        normals = tuple(sub(point, origin) for point in points)
        require(all(norm_sq(n) == 1 for n in normals), "Intersection radii")
        require(add(origin, add(*normals)) == other, "Recovery from both directions")
        line = scale(Q(5, 6), sub(other, origin))
        require(norm_sq(line) == 1, "Line direction")
        tangents = (scale(line[0], quarter_turn(normals[0])),
                    scale(-line[0], quarter_turn(normals[1])))
        for normal, tangent in zip(normals, tangents, strict=True):
            require(norm_sq(tangent) == 1 and dot(normal, tangent) == 0, "Arc frame")

        for i, e in enumerate(normals):
            require(arc_coefficients(e, normals[i], tangents[i]) == (0, 0),
                    "Coincident arc")
            require(arc_coefficients(e, normals[1 - i], tangents[1 - i])
                    == (-Q(48, 25), -Q(32, 25)), "Strictly negative arc threshold")
            require(2 * dot(e, line) == Q(6, 5), "Strictly positive line threshold")
        print(f"center {origin[0]},{origin[1]}: both median thresholds vanish for 0 < delta < 1")

    parameter = Q(1, 50)
    delta = 4 * parameter / (1 + parameter**2)
    root = (1 - parameter**2) / (1 + parameter**2)
    require(0 < delta < 1 and root > 0 and root**2 + delta**2 / 4 == 1,
            "Rational parametrization")
    normal = sub(points[0], u)
    tangent = quarter_turn(normal)
    chord = add(scale(delta**2 / 2, normal), scale(delta * root, tangent))
    require(norm_sq(chord) == delta**2 and norm_sq(sub(chord, normal)) == 1,
            "Arc chord")
    require(arc_coefficients(scale(-1, normal), normal, tangent) == (0, -2),
            "Antipodal sign")
    print(f"rational chord at delta={delta}: unit distance to the support center, antipodal sign negative")

    for point in points:
        for origin, other in ((u, w), (w, u)):
            radial = sub(point, other)
            tangent = quarter_turn(radial)
            center_difference = sub(other, origin)
            linear = 4 * dot(center_difference, tangent)
            quadratic = -4 * dot(center_difference, radial)
            # On the circle of 'other', the squared distance from 'origin'
            # minus one is (linear*t + quadratic*t^2)/(1+t^2).
            require(abs(linear) == Q(96, 25) and quadratic == Q(72, 25),
                    "Transverse coefficients")
            require(abs(linear) > abs(quadratic), "Opposite strict sides for 0 < |t| < 1")
    print("both intersections in both circle orders: strict opposite sides for 0 < |t| < 1")
    print("Exact local geometry passed.")


if __name__ == "__main__":
    main()
