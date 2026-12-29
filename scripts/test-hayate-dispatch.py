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


class CleanupTest(unittest.TestCase):
    def setUp(self):
        self.slot = {"Adt": {"id": {"Adt": 3}}}
        self.ptr = {"kind": {"Fun": {"Regular": 0}}}
        self.drop = {"kind": "Precise", "fn_ptr": self.ptr,
                     "place": {"kind": {"Local": 1}, "ty": self.slot}}
        body = {"body": [{"terminator": {"kind": {"Drop": self.drop}}}],
                "locals": {"locals": [None, {"index": 1, "ty": self.slot}]}}
        self.decl = dict(meta("fixture::caller"), body={"Unstructured": body})
        self.trait = {"id": 0, "generics": {"types": [self.slot]}}
        item = {"impl_ref": {"id": 0}, "trait_ref": self.trait, "item_id": {"Method": 0},
                "reuses_default": False}
        self.sig = {"is_unsafe": True, "abi": "Rust", "is_variadic": False,
                    "inputs": [{"Ref": ["Erased", self.slot, "Mut"]}],
                    "output": {"Adt": {"id": "Tuple", "generics": {
                        "regions": [], "types": [], "const_generics": [], "trait_refs": []}}}}
        d = dict(meta("fixture::Value::impl::drop_glue"), signature=self.sig,
                 def_id=0, src={"TraitImpl": item})
        self.c = object.__new__(Crate)
        self.c.functions = [d]
        self.c.mod = {"trait_decls": [meta("core::marker::Destruct")],
                      "trait_impls": [{"impl_trait": deepcopy(self.trait)}]}

    def check(self):
        return dispatch.cleanup(self.c, self.decl, 0)

    def test_precise(self):
        self.assertEqual(self.check(), 0)

    def test_imprecise(self):
        self.drop["kind"] = "Unknown"
        with self.assertRaisesRegex(ValueError, "imprecise drop"):
            self.check()

    def test_receiver(self):
        self.sig["inputs"][0]["Ref"][2] = "Shared"
        with self.assertRaisesRegex(ValueError, "cleanup receiver"):
            self.check()

    def test_implementation(self):
        self.trait["generics"]["types"] = [BOOL]
        with self.assertRaisesRegex(ValueError, "destructor implementation"):
            self.check()

    def test_return_type(self):
        self.sig["output"] = BOOL
        with self.assertRaisesRegex(ValueError, "cleanup signature"):
            self.check()


if __name__ == "__main__":
    unittest.main()
