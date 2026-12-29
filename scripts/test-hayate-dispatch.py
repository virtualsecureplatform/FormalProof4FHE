"""Exercise the call resolver without invoking Cargo or Lean."""
from copy import deepcopy
import sys
from types import SimpleNamespace
import unittest

sys.dont_write_bytecode = True
from hayate_rust import dispatch
from hayate_rust.project import Crate

BYTE = {"Literal": {"UInt": "U8"}}
BOOL = {"Literal": "Bool"}


def meta(name, types=None):
    parts = [{"Ident": [part, 0]} for part in name.split("::")]
    if types is not None:
        parts.append({"Instantiated": {"skip_binder": {"types": types}}})
    return {"item_meta": {"name": parts}}


def adt(index):
    return {"Adt": {"id": {"Adt": index}}}


def variant(index, name, ty):
    return {"id": index, "name": name, "fields": [{"ty": ty}],
            "discriminant": {"Scalar": {"Signed": ["Isize", str(index)]}}}


class ControlFlowTest(unittest.TestCase):
    def setUp(self):
        self.never = adt(0)
        self.residual = adt(1)
        self.flow = adt(2)
        self.variants = [variant(0, "Continue", BYTE), variant(1, "Break", self.residual)]
        self.crate = object.__new__(Crate)
        self.crate.types = [
            meta(dispatch.INFALLIBLE),
            dict(meta("core::result::Result", [self.never, BOOL]), kind={
                "Enum": [variant(0, "Ok", self.never), variant(1, "Err", BOOL)]}),
            dict(meta("core::ops::control_flow::ControlFlow"), kind={"Enum": self.variants}),
        ]

    def check(self):
        dispatch.branch(self.crate, self.flow, BYTE, BOOL, ("fixture",))

    def test_branch(self):
        self.check()

    def test_swapped_discriminants(self):
        self.variants[0]["discriminant"] = self.variants[1]["discriminant"]
        with self.assertRaisesRegex(ValueError, "ControlFlow variant"):
            self.check()

    def test_continue(self):
        self.variants[0]["fields"][0]["ty"] = BOOL
        with self.assertRaisesRegex(ValueError, "continue payload"):
            self.check()

    def test_residual(self):
        self.crate.types[0] = meta("core::option::Option")
        with self.assertRaisesRegex(ValueError, "break payload"):
            self.check()


class DispatchTest(unittest.TestCase):
    def setUp(self):
        self.fn = {"FnDef": {"skip_binder": {"kind": {"Fun": {"Regular": 0}}}}}
        self.pair = {"Adt": {"id": "Tuple", "generics": {"types": [BYTE]}}}
        self.inputs = [{"Ref": ["Erased", self.fn, "Shared"]}, self.pair]
        self.generics = {"types": deepcopy([self.fn, self.pair])}
        ref = {"kind": {"BuiltinOrAuto": {"builtin_data": "Fn"}},
               "trait_decl_ref": {"skip_binder": {"generics": self.generics}}}
        self.call = {
            "func": {"Regular": {"kind": {"Trait": [ref, 0]}}},
            "args": [{"Move": {"ty": ty, "kind": {"Local": i + 1}}}
                     for i, ty in enumerate(self.inputs)],
            "dest": {"ty": BOOL, "kind": {"Local": 0}},
        }
        self.sig = {"abi": "Rust", "is_unsafe": False, "is_variadic": False,
                    "inputs": [BYTE], "output": BOOL}
        self.crate = SimpleNamespace(resolve=lambda x: x,
            functions=[dict(meta("fixture::item"), def_id=0, signature=self.sig)],
            callee=lambda _: "core::ops::function::Fn::call")
        body = {"body": [{"terminator": {"kind": {"Call": {"call": self.call}}}}],
                "locals": {"locals": [{"index": i, "ty": ty}
                                      for i, ty in enumerate([BOOL, *self.inputs])]}}
        self.decl = dict(meta("fixture::caller"), body={"Unstructured": body})

    def check(self):
        return dispatch.resolve(self.crate, {}, self.decl, 0)

    def test_call(self):
        self.assertEqual(self.check(), 0)

    def test_receiver(self):
        self.generics["types"][0] = BYTE
        with self.assertRaisesRegex(ValueError, "Fn receiver"):
            self.check()

    def test_argument_tuple(self):
        self.pair["Adt"]["generics"]["types"] = [BOOL]
        with self.assertRaisesRegex(ValueError, "Fn arguments"):
            self.check()

    def test_incompatible_signature(self):
        self.sig["inputs"] = [BOOL]
        with self.assertRaisesRegex(ValueError, "argument type"):
            self.check()

    def test_unsafe(self):
        self.sig["is_unsafe"] = True
        with self.assertRaisesRegex(ValueError, "unsafe call"):
            self.check()


if __name__ == "__main__":
    unittest.main()
