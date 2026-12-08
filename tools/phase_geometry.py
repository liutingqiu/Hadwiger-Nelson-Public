"""Symbolic positive-root branches of the 69-label phase family."""

import sympy as sp

import phase_fixed_geometry as fixed_geometry


X, Y, A = sp.symbols("x y a", real=True)
SQRT3 = sp.sqrt(3)
I = sp.I
ZETA = (1 + I * SQRT3) / 2
RHO = (SQRT3 + I) / 2
CENTERS = (0, 1, ZETA)
DIRECTIONS = tuple(RHO * ZETA**slot for slot in range(6))
NEAR_PAIR_POWERS = (0, 1, 1, 0, 2, 2)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def endpoint(center, slot):
    return sp.expand(CENTERS[center] + (X + I * Y) * DIRECTIONS[slot])


def make_branches(near_pairs):
    branches = {}
    for index, (left, right) in enumerate(near_pairs):
        left_expr = endpoint(left[1], left[2])
        right_expr = endpoint(right[1], right[2])
        difference = sp.expand(right_expr - left_expr)
        expected = sp.expand(ZETA**NEAR_PAIR_POWERS[index] *
                            (1 - SQRT3 * (X + I * Y)))
        require(sp.simplify(difference - expected) == 0,
                f"near-pair difference identity failed at index {index}")
        midpoint = sp.expand((left_expr + right_expr) / 2)

        # At phase zero, the fixed geometry labels the positively oriented branch -1.
        # The oriented circle offset is a*I*difference, so the branch sign is
        # -side for the stored U label.
        for side in (-1, 1):
            key = ("U", left[1], left[2], right[1], right[2], side)
            branches[key] = sp.expand(midpoint - side * A * I * difference)
    return branches
