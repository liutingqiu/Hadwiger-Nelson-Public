import unittest

from tools.verify_star import STEPS, SCALE, positive_minors


class StarCertificateTests(unittest.TestCase):
    def test_fixed_vector(self):
        self.assertEqual(positive_minors(STEPS) % 1000000007, 966791430)

    def test_missing_lag(self):
        with self.assertRaisesRegex(ValueError, "56 integer thresholds"):
            positive_minors(STEPS[:-1])

    def test_singular_leading_block(self):
        with self.assertRaisesRegex(ValueError, "order 2"):
            positive_minors((SCALE, *STEPS[1:]))
