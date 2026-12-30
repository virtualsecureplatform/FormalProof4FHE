"""Release scalar assignment tests, including negative extraction cases."""
from types import SimpleNamespace
import sys
import unittest

sys.dont_write_bytecode = True
from hayate_rust import words


def place(i, ty=words.USIZE):
    return {"kind": {"Local": i}, "ty": ty}


def assign(d, x):
    return {"kind": {"Assign": [d, x]}}


class WordTest(unittest.TestCase):
    def setUp(self):
        self.c = SimpleNamespace(resolve=lambda ty: ty)
        self.bin = [{"Add": "Wrap"}, {"Copy": place(1)}, {"Move": place(2)}]
        self.st = assign(place(1), {"BinaryOp": self.bin})
        self.flag = {"Const": {"ty": words.BOOL, "kind": {"Literal": {"Bool": True}}}}
        self.val = assign(place(3, words.BOOL), {"Use": [self.flag, "Yes"]})
        block = {"statements": [{"kind": {"StorageLive": 3}}, self.st, {"kind": "Nop"}, self.val],
                 "terminator": {"kind": "Return"}}
        self.f = SimpleNamespace(key="f", locals=[place(0), place(1), place(2), place(3, words.BOOL)],
                                 blocks=[block])

    def read(self, views=None, producers=None):
        return words.inventory(self.c, self.f, {}, (producers or {}, {}, {}, views or {}), False)

    def test_read_before_write(self):
        w, b = self.read()[0]
        self.assertEqual((w.ordinal, w.slot, w.op, w.reads()), (1, 1, "add", [1, 2]))
        self.assertEqual(b, words.Write(2, 3, "literal", (("literal", 1),)))

    def test_boolean_false(self):
        self.flag["Const"]["kind"]["Literal"]["Bool"] = False
        self.assertEqual(self.read()[0][-1].args, (("literal", 0),))

    def test_boolean_literal(self):
        self.flag["Const"]["kind"]["Literal"]["Bool"] = 1
        self.assertRaisesRegex(ValueError, "Boolean constant", self.read)

    def test_overflow_mode(self):
        self.bin[0] = {"Shl": "Checked"}
        self.assertRaisesRegex(ValueError, "overflow mode", self.read)

    def test_division_mode(self):
        self.bin[0] = {"Div": "UB"}
        self.assertEqual(self.read()[0][0].op, "div")
        self.bin[0] = {"Rem": "Wrap"}
        self.assertRaisesRegex(ValueError, "overflow mode", self.read)

    def test_wrong_result(self):
        self.bin[0] = "Eq"
        self.assertRaisesRegex(ValueError, "word operation", self.read)

    def test_mismatched_register(self):
        self.f.locals[2]["ty"] = words.BOOL
        self.assertRaisesRegex(ValueError, "type", self.read)

    def test_viewed_input(self):
        self.assertRaisesRegex(ValueError, "word view", self.read, {2: ".truth"})

    def test_existing_calculation(self):
        self.assertEqual(self.read({3: ".truth"}, {(0, 1): ".boolean"}), {})

    def test_installed_driver(self):
        self.f.key = "helper92"
        self.assertEqual(self.read(), {})

    def test_inputs(self):
        self.f.arity = 3
        sig = {"signature": {"inputs": [words.USIZE, words.USIZE, words.BOOL]}}
        self.assertEqual(words.inputs(self.c, self.f, sig), [1, 2])
        self.f.locals[2]["ty"] = words.BOOL
        self.assertRaisesRegex(ValueError, "input type", words.inputs, self.c, self.f, sig)

    def test_reads_through_copy(self):
        from hayate_rust import tag_reads
        block = self.f.blocks[0]
        block["statements"].insert(0, assign(place(2), {"Use": [{"Copy": place(1)}, "Yes"]}))
        q = SimpleNamespace(f=self.f, c=self.c, sel={}, args={}, end=lambda i: "Return")
        self.assertEqual(tag_reads.hints(q, {}, False, writes=self.read()), [[], [1]])
        self.assertEqual(tag_reads.hints(q, {}, False), [[]])

    def test_nested_place(self):
        self.bin[2]["Move"]["kind"] = {"Projection": [place(2), "Deref"]}
        self.assertEqual([w.slot for w in self.read()[0]], [3])


if __name__ == "__main__":
    unittest.main()
