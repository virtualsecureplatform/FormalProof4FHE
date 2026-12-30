"""Focused negative checks for the release call signature comparison."""
import copy
import sys
from types import SimpleNamespace
import unittest

sys.dont_write_bytecode = True
from hayate_rust.foreign import check_call, type_key


class ExternalCallTest(unittest.TestCase):
    def setUp(self):
        self.crate = SimpleNamespace(resolve=lambda value: value)
        shared = {"Ref": [{"Body": 5}, {"Literal": {"UInt": "U8"}}, "Shared"]}
        declared = copy.deepcopy(shared)
        declared["Ref"][0] = {"Var": {"Bound": [0, 0]}}
        self.arg = {"ty": copy.deepcopy(shared), "kind": {"Local": 1}}
        self.call = {
            "func": {"Regular": {"kind": {"Fun": {"Regular": 2}}}},
            "args": [{"Move": self.arg}],
            "dest": {"ty": {"Literal": "Bool"}, "kind": {"Local": 0}},
        }
        self.caller = SimpleNamespace(
            key="caller", blocks=[{"terminator": {"kind": {"Call": {"call": self.call}}}}],
            locals=[{"ty": {"Literal": "Bool"}}, {"ty": shared}])
        self.decl = {"def_id": 2, "signature": {
            "inputs": [declared], "output": {"Literal": "Bool"}}}
        self.desc = SimpleNamespace(symbol="predicate", kind="boolean")

    def check(self, mode="predicate", projected=(None,)):
        check_call(self.crate, self.caller, 0, mode, projected, self.decl, self.desc)

    def test_caller_regions(self):
        self.check()

    def test_mutability(self):
        self.arg["ty"]["Ref"][2] = "Mut"
        with self.assertRaisesRegex(ValueError, "argument type"):
            self.check()

    def test_argument_local(self):
        self.caller.locals[1]["ty"] = {"Literal": "Bool"}
        with self.assertRaisesRegex(ValueError, "argument local"):
            self.check()

    def test_destination(self):
        self.call["dest"]["ty"] = {"Literal": {"UInt": "U8"}}
        with self.assertRaisesRegex(ValueError, "destination type"):
            self.check()

    def test_destination_local(self):
        self.caller.locals[0]["ty"] = {"Literal": {"UInt": "U8"}}
        with self.assertRaisesRegex(ValueError, "destination local"):
            self.check()

    def test_arity(self):
        with self.assertRaisesRegex(ValueError, "argument count"):
            self.check(projected=())

    def test_definition(self):
        self.decl["def_id"] += 1
        with self.assertRaisesRegex(ValueError, "callee ID"):
            self.check()

    def test_discard_result(self):
        self.desc.kind = "result"
        with self.assertRaisesRegex(ValueError, "call mode"):
            self.check(mode="visit")

    def test_nominal_identity_and_constants(self):
        def key(ident, n):
            return type_key(self.crate, {"Adt": {"id": {"Adt": ident},
                "generics": {"const_generics": [{"Literal": str(n)}]}}})
        self.assertNotEqual(key(1, 6), key(2, 6))
        self.assertNotEqual(key(1, 6), key(1, 2))


if __name__ == "__main__":
    unittest.main()
