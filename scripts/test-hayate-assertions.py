"""Check the association between MIR assertions and their Boolean definitions."""
from types import SimpleNamespace
import sys
import unittest

sys.dont_write_bytecode = True
from hayate_rust import assertions as checks


def place(i, ty=checks.USIZE):
    return {"kind": {"Local": i}, "ty": ty}


def literal(n):
    k = {"Literal": {"Scalar": {"Unsigned": ["Usize", str(n)]}}}
    return {"Const": {"kind": k, "ty": checks.USIZE}}


class AssertionTest(unittest.TestCase):
    def setUp(self):
        self.c = SimpleNamespace(resolve=lambda ty: ty)
        self.check = {"check_kind": {"BoundsCheck": {"index": {"Copy": place(2)},
                                                     "len": literal(9)}},
                      "expected": True, "cond": {"Move": place(3, checks.BOOL)}}
        self.op = ["Lt", {"Copy": place(1)}, literal(9)]
        self.assignment = [place(3, checks.BOOL), {"BinaryOp": self.op}]
        self.block = {"statements": [{"kind": {"StorageLive": 3}}, {"kind": "Nop"},
                                     {"kind": {"Assign": self.assignment}}],
                      "terminator": {"kind": {"Assert": {"assert": self.check, "target": 1}}}}
        self.f = SimpleNamespace(key="f", blocks=[self.block, {"terminator": {"kind": "Return"}}],
                                 locals=[place(0), place(1), place(2), place(3, checks.BOOL),
                                         place(4, checks.BOOL)])

    def read(self):
        return checks.inventory(self.c, self.f)

    def test_executed_copy_and_projected_ordinal(self):
        self.assertEqual(self.read(), [checks.Test(0, 1, 1, 3, "bound", ("reg", 1), ("literal", 9))])

    def divisor(self, variant):
        self.check.update(expected=False, check_kind={variant: {"Copy": place(2)}})
        self.op[:] = ["Eq", {"Copy": place(1)}, literal(0)]

    def test_divisors(self):
        for variant, kind in [("DivisionByZero", "division"), ("RemainderByZero", "remainder")]:
            self.divisor(variant)
            self.assertEqual(self.read()[0].kind, kind)
            self.assertEqual(self.read()[0].left, ("reg", 1))

    def test_zero_required(self):
        self.divisor("RemainderByZero")
        self.op[2] = literal(1)
        self.assertRaisesRegex(ValueError, "predicate", self.read)

    def test_strict_comparison(self):
        self.op[0] = "Le"
        self.assertRaisesRegex(ValueError, "predicate", self.read)

    def test_polarity(self):
        self.check["expected"] = False
        self.assertRaisesRegex(ValueError, "polarity", self.read)

    def test_moved_local(self):
        self.check["cond"] = {"Move": place(4, checks.BOOL)}
        self.assertRaisesRegex(ValueError, "definition", self.read)

    def test_last_statement(self):
        self.block["statements"].append({"kind": "Nop"})
        self.assertRaisesRegex(ValueError, "missing comparison", self.read)

    def test_unknown_kind(self):
        self.check["check_kind"] = {"Overflow": {}}
        self.assertRaisesRegex(ValueError, "assertion kind", self.read)

    def test_bool_declaration(self):
        self.f.locals[3]["ty"] = checks.USIZE
        self.assertRaisesRegex(ValueError, "assertion type", self.read)

    def test_copy_type(self):
        self.op[1]["Copy"]["ty"] = {"Literal": {"UInt": "U32"}}
        self.assertRaisesRegex(ValueError, "assertion type", self.read)

    def test_bound_width(self):
        self.op[2] = literal(2**64-1)
        self.assertEqual(self.read()[0].right, ("literal", 2**64-1))
        self.op[2] = literal(2**64)
        self.assertRaisesRegex(ValueError, "literal", self.read)

    def test_invalid_target(self):
        self.block["terminator"]["kind"]["Assert"]["target"] = -1
        self.assertRaisesRegex(ValueError, "target", checks.comparison, self.c, self.f, 0)


if __name__ == "__main__":
    unittest.main()
