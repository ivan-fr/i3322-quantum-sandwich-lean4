import unittest
from fractions import Fraction

from verify_i3322 import check_published_interval


class IntervalTests(unittest.TestCase):
    def test_publication_bounds(self):
        lower = Fraction("0.2508753845139523")
        upper = Fraction("0.2508753845157763")
        self.assertEqual(check_published_interval(lower, upper), upper - lower)
        for lo, hi in [(lower - Fraction(1, 10**17), upper),
                       (lower, Fraction("0.2508753845157764")),
                       (lower, Fraction("0.2508753845149999")),
                       (upper, lower)]:
            with self.subTest(lo=lo, hi=hi), self.assertRaises(ValueError):
                check_published_interval(lo, hi)


if __name__ == "__main__":
    unittest.main()
