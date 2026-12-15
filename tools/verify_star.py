#!/usr/bin/env python3
"""Check the fixed degree-24 obstruction and optionally replay the wave inputs."""

import argparse
import hashlib
import sys
import tempfile
from fractions import Fraction
from pathlib import Path


WAVE = Fraction(2038573446989, 500000000000000000)
BETA = Fraction(8031, 10**12)
LIMIT = Fraction(3, 2) * (WAVE - Fraction(1, 245593))
TARGET = LIMIT + Fraction(1, 10**15)
CREDIT = Fraction(184767143, 554206616164200000)
SCALE = 100000
STEPS = (
    10858, 18144, 11607, 12403, 12510, 14610, 12595, 22370,
    13394, 13634, 16409, 11636, 17400, 13416, 13702, 16703,
    12359, 16519, 12875, 17220, 12608, 20094, 10315, 24481,
    9712, 25060, 10767, 21743, 12904, 19279, 12037, 18015,
    12599, 16020, 15794, 14253, 20853, 13633, 19998, 14028,
    19901, 14686, 19954, 14135, 18829, 14494, 16402, 17823,
    14022, 19701, 13598, 16221, 14867, 15800, 14741, 17788,
)
INPUTS = {
    "cap22_finite_edge.py": "beda4789cf9c4b849c4b25d2b9088b8a63d36035fac5ce955c4dcd868a7b4fb7",
    "cap22_finite_star.py": "5ed6f123a6170050dbb94f1cf4e53d3de03eb85fa41f2a8226b3cb3e109f50d8",
    "cap22_finite_edge_profile.json": "1030f47da823fec0b4e2857749f711b9f485de1d40c603b00743b42fd6843e8e",
}


def positive_minors(steps):
    """Return the determinant after checking all leading minors by Bareiss elimination."""
    if len(steps) != 56 or any(type(step) is not int or not 0 <= step <= SCALE for step in steps):
        raise ValueError("expected 56 integer thresholds on the fixed grid")
    column = [24 * step**2 - SCALE**2 for step in (SCALE, *steps)]
    matrix = [[column[abs(row - col)] for col in range(57)] for row in range(57)]
    previous = 1
    for index, pivot_row in enumerate(matrix):
        pivot = pivot_row[index]
        if pivot <= 0:
            raise ValueError(f"nonpositive leading minor of order {index + 1}")
        for row in matrix[index + 1:]:
            for col in range(index + 1, 57):
                numerator = pivot * row[col] - row[index] * pivot_row[col]
                row[col], remainder = divmod(numerator, previous)
                if remainder:
                    raise ArithmeticError("inexact Bareiss division")
        previous = pivot
    return previous


def check_steps(rows):
    """Check both sides of each first crossing at the fixed Fourier residual."""
    residual = TARGET - CREDIT
    required = residual * 923677693607 * 10**10 * SCALE
    for index, step in enumerate(STEPS):
        def excess(units):
            return 2 * sum(
                area * max(0, mean * SCALE + units * moments[index])
                for area, mean, moments, _ in rows
            )

        if not excess(step - 1) < required <= excess(step):
            raise ValueError(f"threshold mismatch for frequency {index + 1}")


def replay(directory):
    import flint

    if flint.__version__ != "0.9.0":
        raise ValueError("use python-flint 0.9.0")
    with tempfile.TemporaryDirectory() as temporary:
        for name, digest in INPUTS.items():
            content = (directory / name).read_bytes()
            if hashlib.sha256(content).hexdigest() != digest:
                raise ValueError(f"unexpected SHA-256 for {name}")
            (Path(temporary) / name).write_bytes(content)
        sys.path.insert(0, temporary)
        import cap22_finite_star as star

        wave = star.check(star.p)
        if Fraction(wave["edge_probability_upper"]) != WAVE or star.p["x"] != 923677693607:
            raise ValueError("wave mismatch")
        rows = star.source_data()
        outside = [row for row in rows if row[3]]
        native = star.saturated_boxes()
        if (len(rows), len(outside), len(native)) != (14464, 14148, 252):
            raise ValueError("unexpected box counts")
        star.power_certificate(rows, 23, BETA)
        for degree in range(24, 28):
            credit = star.large_degree(native, degree)
            if degree == 24 and credit != CREDIT:
                raise ValueError("degree-24 native credit mismatch")
            star.power_certificate(outside, degree, BETA - credit)
        if star.large_degree(native, 28) < BETA:
            raise ValueError("insufficient native tail")
        check_steps(outside)
        print("Wave, all degree ranges at 8031/10^12 and 56 fixed crossings verified.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, help="directory of pinned wave files")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run without -O so upstream assertions are active.")
    coefficient = WAVE - 2 * BETA / 3
    if not 245592 * coefficient < 1 <= 245593 * coefficient:
        raise ValueError("edge endpoint mismatch")
    print(f"Input coefficient {coefficient} gives strict endpoint 245592.")
    print(f"beta* = {TARGET}, Fourier residual = {TARGET - CREDIT}")
    determinant = positive_minors(STEPS)
    if len(str(determinant)) != 645 or determinant % 1000000007 != 966791430:
        raise ValueError("unexpected determinant fingerprint")
    print("All 57 leading minors positive for the supplied vector.")
    if args.upstream is not None:
        replay(args.upstream)
    else:
        print("Offline check only. Wave and threshold generation were not replayed.")


if __name__ == "__main__":
    main()
