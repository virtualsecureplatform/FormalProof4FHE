"""Check associations between Rust assertions, index places and metadata."""
from types import SimpleNamespace
import sys
import unittest

sys.dont_write_bytecode = True
from hayate_rust import assertions, indexing

WORD = assertions.USIZE
SLICE = {"Slice": WORD}
REF = {"Ref": [{"Body": 1}, SLICE, "Shared"]}
PTR = {"RawPtr": [SLICE, "Shared"]}


def local(i, ty=WORD):
    return {"kind": {"Local": i}, "ty": ty}


def project(base, op, ty=WORD):
    return {"kind": {"Projection": [base, op]}, "ty": ty}


def literal(n):
    return {"kind": {"Literal": {"Scalar": {"Unsigned": ["Usize", str(n)]}}}, "ty": WORD}


def assign(d, x):
    return {"kind": {"Assign": [d, x]}}


def load(d, v):
    return assign(d, {"Use": [{"Copy": v}, "No"]})


class IndexTest(unittest.TestCase):
    def setUp(self):
        self.c = SimpleNamespace(resolve=lambda x: x)
        self.base = project(local(3, REF), "Deref", SLICE)
        self.meta = load(local(2), project(local(3, REF), "PtrMetadata"))
        self.before = [self.meta, assign(local(4, assertions.BOOL), {})]
        self.locals = [local(0), local(1), local(2), local(3, REF), local(4, assertions.BOOL),
                       local(5, PTR), local(6, REF), local(7, REF)]
        self.f = SimpleNamespace(key="f", locals=self.locals, blocks=[{"statements": self.before}])
        self.check = assertions.Test(0, 1, 1, 4, "bound", ("reg", 1), ("reg", 2))
        self.op = {"offset": {"Copy": local(1)}, "from_end": False}
        self.steps = []

    def read(self):
        return indexing.access(self.c, self.f, 1, self.check, self.steps, self.base, self.op)

    def test_slice(self):
        self.assertEqual(self.read(), indexing.Access(0, ("reg", 1), ("reg", 2)))

    def test_changed_length(self):
        self.steps.append({"kind": {"StorageLive": 2}})
        self.assertRaisesRegex(ValueError, "changed index operands", self.read)

    def test_wrong_index(self):
        self.op["offset"] = {"Copy": local(2)}
        self.assertRaisesRegex(ValueError, "unmatched index", self.read)

    def test_reverse(self):
        self.op["from_end"] = True
        self.assertRaisesRegex(ValueError, "reverse index", self.read)

    def test_wrong_reference(self):
        self.base = project(local(6, REF), "Deref", SLICE)
        self.assertRaisesRegex(ValueError, "slice pointer", self.read)

    def test_array_length(self):
        self.base = local(7, {"Array": [WORD, literal(4)]})
        self.check = self.check._replace(right=("literal", 4))
        self.assertEqual(self.read().length, ("literal", 4))
        self.base["ty"]["Array"][1] = literal(5)
        self.assertRaisesRegex(ValueError, "unmatched index", self.read)

    def test_fixed_index(self):
        self.base = local(7, {"Array": [WORD, literal(2)]})
        self.check = None
        self.op["offset"] = {"Const": literal(1)}
        self.assertEqual(self.read().index, ("literal", 1))
        self.op["offset"] = {"Const": literal(2)}
        self.assertRaisesRegex(ValueError, "constant index", self.read)

    def reload(self):
        self.raw = {"kind": "Shared", "place": self.base,
                    "ptr_metadata": {"Copy": project(local(3, REF), "PtrMetadata")}}
        self.before[:1] = [load(local(3, REF), project(local(0), "Deref", REF)),
                           assign(local(5, PTR), {"RawPtr": self.raw}),
                           load(local(2), project(local(5, PTR), "PtrMetadata"))]
        self.base = project(local(6, REF), "Deref", SLICE)
        self.steps = [load(local(6, REF), project(local(0), "Deref", REF))]

    def test_reload(self):
        self.reload()
        self.assertEqual(self.read().ordinal, 1)

    def test_changed_pointer(self):
        self.reload()
        self.raw["kind"] = "Mut"
        self.assertRaisesRegex(ValueError, "temporary metadata", self.read)

    def test_changed_field(self):
        self.reload()
        self.steps = [load(local(6, REF), project(local(7), "Deref", REF))]
        self.assertRaisesRegex(ValueError, "reloaded slice", self.read)

    def test_recursive_walk(self):
        first = project(self.base, {"Index": self.op})
        outer = {"offset": {"Const": literal(0)}, "from_end": False}
        self.assertEqual(list(indexing.projections(project(first, {"Index": outer}))),
                         [(first, outer), (self.base, self.op)])


if __name__ == "__main__":
    unittest.main()
