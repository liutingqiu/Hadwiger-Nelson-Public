#!/usr/bin/env python3
"""Reconstruct four rational certificates and compare their Lean source exactly."""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path

from cluster_certificate import make_cluster_json_cert, render_lean_module

ROOT = Path(__file__).resolve().parents[1]
CASES = [
    ("Lower0330", "33/100", "checkpoints_v4/p2_expC_d0.330_polygons.json", 2000, 4000, 5000),
    ("Upper0660", "33/50", "checkpoints_v4/p1_expB_d0.66_polygons.json", 20000, 50000, 50000),
    ("Lower0320", "8/25", "checkpoints_v5/target2_lower_best_t2l_4p_d0.320_polygons.json", 20000, 50000, 50000),
    ("Upper06615", "1323/2000", "checkpoints_v5/target2_upper_best_t2u_splitM22_d0.6615_polygons.json", 200000, 500000, 500000),
]


def main() -> None:
    if not __debug__:
        raise SystemExit("Run without -O: the rational checker uses assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate the four derived Lean modules.")
    args = parser.parse_args()
    for suffix, distance, relative, p_den, w_den, v_den in CASES:
        module = f"OffDiagSix{suffix}"
        source = f"data/track_b/{relative}"
        cert, stats = make_cluster_json_cert(
            ROOT / source,
            name=module,
            d_last_rat=Fraction(distance),
            p_den=p_den,
            w_den=w_den,
            v_den=v_den,
            r_nbr=2,
            r_gap=2,
        )
        rendered = render_lean_module(
            cert=cert,
            module_name=module,
            header_comment=(
                f"Rational periodic-cluster certificate for (1,1,1,1,1,{distance}).\n"
                f"Reproduce with: python3 tools/verify_release.py --write\n"
                f"Input: {source}\n"
                "The coloring theorem is quantified over the custom ArchOrderedField class.\n"
                "A standard-real instance and Euclidean-distance bridge are not included."
            ),
            cert_name=f"cert{suffix}",
            prefix=f"c{suffix}",
            cert_thm_name=f"certificate_{suffix.lower()}_valid",
            main_thm_name=f"coloring_{suffix.lower()}_valid",
            max_heartbeats=5_000_000,
        )
        output = ROOT / "lean" / "HadwigerNelson" / f"{module}.lean"
        if args.write:
            output.write_text(rendered, encoding="utf-8")
        elif not output.exists() or output.read_text(encoding="utf-8") != rendered:
            raise SystemExit(f"Certificate source mismatch: {output.relative_to(ROOT)}")
        print(json.dumps({"module": module, "distance": distance, "rational_check": "pass", **stats}), flush=True)


if __name__ == "__main__":
    main()
