"""Reject boundary leaks, overlapping disks and stronger-than-stated CNFs."""

from fractions import Fraction
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from verify_annulus import check_disk_separation, check_radii, check_three_color_encoding, field_bounds, rational_point


class AnnulusCheckerTests(unittest.TestCase):
    def test_open_boundary_is_rejected(self):
        with self.assertRaises(ValueError):
            check_radii([rational_point("3/4", 0)], rational_point(0, 0),
                        Fraction(1, 2), Fraction(1, 4), field_bounds())

    def test_overlapping_sampling_disks_are_rejected(self):
        with self.assertRaises(ValueError):
            check_disk_separation([rational_point(0, 0), rational_point("1/10", 0)],
                                  Fraction(1, 10), field_bounds())

    def test_extra_color_pin_is_rejected(self):
        with self.assertRaises(ValueError):
            check_three_color_encoding(3, [(1, 2, 3), (1,)], 1, [])

    def test_missing_edge_clause_is_rejected(self):
        with self.assertRaises(ValueError):
            check_three_color_encoding(6, [(1, 2, 3), (4, 5, 6), (-1, -4), (-2, -5)], 2, [(0, 1)])


if __name__ == "__main__":
    unittest.main()
