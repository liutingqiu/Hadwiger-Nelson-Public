#!/usr/bin/env python3
"""Check the public effective-box parameters derived from the G29 dual.

The script reuses the public G29 verifier for coordinates, ordered
correspondences, and integer-scaled dual weights.  It checks the finite
parameter calculation for a non-enumerated effective box; it does not build
the box, enumerate its vertices, or solve a new LP.
"""
import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from hashlib import sha256
import json
from math import ceil, isqrt, lcm, prod
import os
from pathlib import Path
import sys


if sys.flags.optimize or os.environ.get("PYTHONOPTIMIZE"):
    raise SystemExit("Run without -O and without PYTHONOPTIMIZE.")

import verify_g29 as g29


NUM, DEN = g29.NUM, g29.DEN
DATA_ROOT = Path(__file__).resolve().parents[1] / "data" / "g29"
EXPECTED_INPUT_SHA256 = {
    "congruences.txt": "f6374e5f79cd4565c36c613656d3b75410c9258a010bf859a1c7cff526f87110",
    "rational_dual.txt": "c30e2b3d3e7b50c01fe3bcdc17df80cf7053f0e73a756ec9965088c8dd50c106",
}

ONE = {0: Fraction(1)}
BASIS = tuple(mask for mask in range(32) if (mask & 27).bit_count() % 2 == 0)
BASIS_SET = set(BASIS)
UNITS = [{mask: Fraction(1)} for mask in BASIS]
SIXTH = {0: Fraction(1, 2), 17: Fraction(1, 2)}
TORSION = [ONE]
for _ in range(1, 6):
    TORSION.append(g29.mul(TORSION[-1], SIXTH))


def hash_file(path):
    digest = sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 16), b""):
            digest.update(chunk)
    return digest.hexdigest()


def check_public_inputs(data_dir):
    for name, expected in EXPECTED_INPUT_SHA256.items():
        path = data_dir / name
        assert hash_file(path) == expected, f"unexpected public input hash: {name}"
    headers = [
        line
        for line in (data_dir / "rational_dual.txt").read_text().splitlines()
        if line.startswith("# exact_lower_bound ")
    ]
    assert headers == [f"# exact_lower_bound {NUM} {DEN}"]
    print(
        "PUBLIC_INPUTS=PASS",
        "congruences_sha256=" + EXPECTED_INPUT_SHA256["congruences.txt"],
        "rational_dual_sha256=" + EXPECTED_INPUT_SHA256["rational_dual.txt"],
        "dual_header=" + f"{NUM}/{DEN}",
    )


def reflect(value, sign):
    return g29.conjugate(value) if sign else value


def key(value):
    return tuple(sorted(value.items()))


def check_field():
    radicals = (3, 11, 5)
    for subset in range(1, 8):
        square = prod(
            value for bit, value in enumerate(radicals) if subset >> bit & 1
        )
        assert isqrt(square) ** 2 != square
    assert 415**2 - 79**2 * 33 == -33728
    for bit, square in ((1, 3), (2, 11), (4, 5), (16, -1)):
        assert g29.basis_mul(bit, bit) == ((0, square),)
    assert dict(g29.basis_mul(8, 8)) == {0: Fraction(415, 8), 3: Fraction(79, 8)}
    assert len(BASIS) == 16
    for left in UNITS:
        assert set(g29.conjugate(left)) <= BASIS_SET
        for right in UNITS:
            assert set(g29.mul(left, right)) <= BASIS_SET
    assert g29.mul(TORSION[-1], SIXTH) == ONE
    assert all(
        g29.mul(value, g29.conjugate(value)) == ONE for value in TORSION
    )
    print(
        "FIELD_PARAMETER_CHECK=PASS",
        "ambient_degree=32",
        "box_basis_dimension=16",
        "negative_conjugate_numerator=-33728",
    )


@cache
def quotient(target, source):
    delta = dict(source)
    norm = g29.mul(delta, g29.conjugate(delta))
    assert set(norm) <= {0, 3}
    real = norm.get(0, Fraction(0))
    radical = norm.get(3, Fraction(0))
    determinant = real**2 - 33 * radical**2
    assert determinant
    inverse = {0: real / determinant, 3: -radical / determinant}
    assert g29.mul(norm, inverse) == ONE
    factor = g29.mul(
        g29.mul(dict(target), g29.conjugate(delta)), inverse
    )
    assert g29.mul(factor, g29.conjugate(factor)) == ONE
    assert set(factor) <= BASIS_SET
    return factor


def isometry(points, left, right):
    source, target = points[left[0]], points[right[0]]
    for sign in (0, 1):
        factor = ONE
        if len(left) > 1:
            before = g29.add(points[left[1]], g29.neg(source))
            after = g29.add(points[right[1]], g29.neg(target))
            factor = quotient(key(after), key(reflect(before, sign)))
        shift = g29.add(
            target, g29.neg(g29.mul(factor, reflect(source, sign)))
        )
        if all(
            g29.add(
                g29.mul(factor, reflect(points[start], sign)), shift
            )
            == points[end]
            for start, end in zip(left, right, strict=True)
        ):
            return factor, sign, shift
    raise AssertionError((left, right))


@cache
def decompose(rotation):
    factor = dict(rotation)
    if factor in TORSION:
        return TORSION.index(factor), (), 0
    generator, power, direction = min(
        (
            key(
                reflect(
                    g29.mul(g29.conjugate(root), factor),
                    flip,
                )
            ),
            power,
            1 - 2 * flip,
        )
        for power, root in enumerate(TORSION)
        for flip in (0, 1)
    )
    assert (
        g29.mul(
            TORSION[power],
            reflect(dict(generator), direction < 0),
        )
        == factor
    )
    return power, generator, direction


def group_rows(points, labels, weights):
    assert len(labels) == len(weights)
    shifts = {}
    totals = Counter()
    signs = Counter()
    for (left, right), weight in zip(labels, weights, strict=True):
        factor, sign, shift = isometry(points, left, right)
        shifts[key(shift)] = shift
        signs[sign] += 1
        power, generator, direction = decompose(key(factor))
        totals[generator] += abs(weight)
        for parity in (0, 1):
            multiplier = 1 - 2 * parity
            rotated = TORSION[(multiplier * power) % 6]
            if generator:
                rotated = g29.mul(
                    rotated,
                    reflect(dict(generator), multiplier * direction < 0),
                )
            assert rotated == reflect(factor, parity)
            transformed = g29.mul(
                rotated,
                reflect(points[left[0]], parity ^ sign),
            )
            assert g29.add(
                transformed, reflect(shift, parity)
            ) == reflect(points[right[0]], parity)
    assert sum(totals.values()) == sum(map(abs, weights))
    pure_torsion_weight = totals.pop((), 0)
    print(
        "ISOMETRIES=PASS",
        "direct=" + str(signs[0]),
        "reflected=" + str(signs[1]),
        "shifts=" + str(len(shifts)),
        "pure_sixth_root_abs_weight=" + str(pure_torsion_weight),
    )
    return list(shifts.values()), sorted(totals.items())


def integral_height(vectors):
    assert all(set(value) <= BASIS_SET for value in vectors)
    denominator = lcm(
        *(
            entry.denominator
            for value in vectors
            for entry in value.values()
        )
    )
    scaled = [
        abs(entry) * denominator
        for value in vectors
        for entry in value.values()
    ]
    assert all(value.denominator == 1 for value in scaled)
    return denominator, int(max(scaled))


def matrix_cost(generator):
    value = dict(generator)
    matrices = [
        [g29.mul(factor, unit) for unit in UNITS]
        for factor in (value, g29.conjugate(value))
    ]
    denominator, _ = integral_height(matrices[0] + matrices[1])
    height = max(
        sum(
            abs(column.get(mask, 0)) * denominator
            for column in matrix
        )
        for matrix in matrices
        for mask in BASIS
    )
    assert height.denominator == 1
    cost = (max(denominator, int(height)) - 1).bit_length()
    assert 0 < cost
    assert max(height, denominator) <= 2**cost
    return denominator, int(height), cost


def fraction_floor(value, scale):
    scaled = value * scale
    return scaled.numerator // scaled.denominator


def calculate_parameters(points, shifts, groups):
    base = [
        g29.mul(root, reflect(value, parity))
        for value in list(points) + list(shifts)
        for root in TORSION
        for parity in (0, 1)
    ]
    initial, height = integral_height(base)
    base_bits = (height - 1).bit_length()
    assert initial == 30578842736930880
    assert height == 362577706737894720
    assert base_bits == 59
    budget = 700000
    costs = [matrix_cost(generator) for generator, _ in groups]
    shares = [
        1 + isqrt(weight * cost)
        for (_, weight), (_, _, cost) in zip(groups, costs, strict=True)
    ]
    total = sum(shares)
    powers = []
    details = []
    error = Fraction(0)
    print(
        "BASE denominator height bits",
        initial,
        height,
        base_bits,
    )
    print(
        "index |weight| denominator max_scaled_row_sum cost radius "
        "direction_factor(mask:coefficient)"
    )
    for index, (
        (generator, weight),
        (denominator, bound, cost),
        share,
    ) in enumerate(zip(groups, costs, shares, strict=True), 1):
        radius = (weight * total) // (2 * budget * share) + 1
        assert weight * total < (2 * radius + 1) * budget * share
        error += Fraction(weight, 2 * radius + 1)
        powers.append((denominator, radius))
        details.append(
            {
                "index": index,
                "weight_abs": weight,
                "denominator": denominator,
                "max_scaled_row_sum": bound,
                "cost": cost,
                "radius": radius,
                "generator": [
                    [mask, coefficient.numerator, coefficient.denominator]
                    for mask, coefficient in generator
                ],
            }
        )
        print(
            index,
            weight,
            denominator,
            bound,
            cost,
            radius,
            " ".join(
                f"{mask}:{coefficient}"
                for mask, coefficient in generator
            ),
        )
    assert len(groups) == 19
    assert sum(radius for _, radius in powers) == 3823090
    assert error < budget < NUM
    assert fraction_floor(error, 10**9) == 699994480447385
    padding = 24
    expansion = (1 + Fraction(2, 2**padding)) ** len(BASIS)
    upper = DEN * expansion / (NUM - budget)
    assert upper < Fraction(1, 4)
    point_bits = base_bits + sum(
        cost * radius
        for (_, _, cost), (_, radius) in zip(costs, powers, strict=True)
    )
    side_bits = point_bits + padding
    vertex_exponent = side_bits * len(BASIS)
    assert point_bits == 18757362
    assert side_bits == 18757386
    assert vertex_exponent == 300118176
    assert upper <= Fraction(1, 4) - Fraction(537847, 10**12)
    gap = Fraction(1, 4) - upper
    gap_floor = fraction_floor(gap, 10**12)
    assert gap_floor == 537847
    print(
        "ROTATION groups sum_radii error_upper_integer budget",
        len(groups),
        sum(radius for _, radius in powers),
        ceil(error),
        budget,
    )
    print(
        "MESH denominator =",
        initial,
        "*",
        " * ".join(
            f"{denominator}^{radius}"
            for denominator, radius in powers
        ),
    )
    print(
        "POINT_BITS",
        point_bits,
        "SIDE_BITS",
        side_bits,
        "VERTICES = 2^",
        vertex_exponent,
    )
    print(
        "EXPANSION",
        expansion,
        "ALPHA_RATIO_UPPER",
        upper,
    )
    print(
        "STRICT_GAP_GE",
        gap,
        "floor_gap_times_10^12",
        gap_floor,
    )
    return {
        "base_denominator": initial,
        "base_height": height,
        "base_height_bits": base_bits,
        "group_count": len(groups),
        "groups": details,
        "radius_sum": sum(radius for _, radius in powers),
        "error_floor_1e9": fraction_floor(error, 10**9),
        "error_budget": budget,
        "point_bits": point_bits,
        "side_bits": side_bits,
        "basis_dimension": len(BASIS),
        "vertex_exponent": vertex_exponent,
        "vertex_count": f"2^{vertex_exponent}",
        "expansion": str(expansion),
        "alpha_ratio_upper": str(upper),
        "gap_floor_1e12": gap_floor,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data-dir", type=Path, default=DATA_ROOT)
    data_dir = parser.parse_args().data_dir
    check_public_inputs(data_dir)
    checked = g29.verify(data_dir)
    check_field()
    shifts, groups = group_rows(
        checked["points"],
        checked["congruence_labels"],
        checked["weights"],
    )
    parameters = calculate_parameters(
        checked["points"],
        shifts,
        groups,
    )
    print(
        json.dumps(
            {
                "result": "EFFECTIVE_BOX_PARAMETERS_CHECKED",
                "g29": checked["summary"],
                "parameters": parameters,
                "scope": [
                    "finite parameter calculation only",
                    "effective box not enumerated",
                    "no new LP or ordinary-color conclusion",
                ],
            },
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
