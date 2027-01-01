"""Control-flow certificates for the projected Rust callers."""
import sys
import unittest

sys.dont_write_bytecode = True
from hayate_rust.joint_ranks import pack, ranks


class Ranks(unittest.TestCase):
    def test_diamond(self):
        blocks, sites = ranks({0: [1, 2], 1: [3], 2: [3], 3: [4], 4: []},
                              {1: 2, 3: 3})
        self.assertEqual(blocks, {0: 0, 1: 0, 2: 0, 3: 1, 4: 2})
        self.assertEqual(sites, {2: 0, 3: 1})

    def test_loop_without_result(self):
        blocks, sites = ranks({0: [1], 1: [2, 3], 2: [1], 3: []}, {0: 5, 3: 7})
        self.assertEqual(blocks, {0: 0, 1: 1, 2: 1, 3: 1})
        self.assertEqual(sites, {5: 0, 7: 1})

    def test_loop_with_result(self):
        with self.assertRaisesRegex(ValueError, "loop"):
            ranks({0: [1], 1: [2, 3], 2: [1], 3: []}, {1: 4})

    def test_duplicate_slot(self):
        with self.assertRaisesRegex(ValueError, "duplicate"):
            ranks({0: [1], 1: []}, {0: 3, 1: 3})

    def test_sparse_little_endian(self):
        self.assertEqual(pack({0: 2, 3: 255}), 0xff000002)
        with self.assertRaisesRegex(ValueError, "fit"):
            pack({4: 256})


if __name__ == "__main__":
    unittest.main()
