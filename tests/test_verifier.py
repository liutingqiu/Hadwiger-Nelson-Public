"""Check that incomplete and forged UNSAT proofs are rejected."""

import sys
from pathlib import Path
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from verify_finite import verify_lrat


class ProofCheckerTests(unittest.TestCase):
    def test_contradictory_units(self):
        result = verify_lrat([(1,), (-1,)], ["3 0 1 2 0"])
        self.assertEqual(result["rup_additions"], 1)

    def test_incomplete_propagation_is_rejected(self):
        with self.assertRaises(ValueError):
            verify_lrat([(1,), (-1,)], ["3 0 1 0"])

    def test_false_unsat_is_rejected(self):
        with self.assertRaises(ValueError):
            verify_lrat([(1,)], ["2 0 1 0"])

    def test_unknown_hint_is_rejected(self):
        with self.assertRaises(ValueError):
            verify_lrat([(1,)], ["2 0 999 0"])


if __name__ == "__main__":
    unittest.main()
