"""Check the higher-order part of the local helper inventory."""
from types import SimpleNamespace
import sys
import unittest

sys.dont_write_bytecode = True
from hayate_rust import support


def meta(name):
    return {"item_meta": {"name": [{"Ident": [s, 0]} for s in name.split("::")]}}


def fn(index):
    return {"FnDef": {"skip_binder": {"kind": {"Fun": {"Regular": index}},
                                     "generics": {"types": []}}}}


def adt(i):
    return {"Adt": {"id": {"Adt": i}, "generics": {"types": []}}}


class SupportTest(unittest.TestCase):
    def setUp(self):
        sig = {"abi": "Rust", "is_variadic": False, "is_unsafe": False,
               "inputs": [], "output": {"Literal": "Bool"}}
        info = {"kind": "FnOnce", "fn_once_impl": {"skip_binder": {"id": 12}},
                "fn_mut_impl": None, "fn_impl": None, "signature": {"skip_binder": sig}}
        self.item = dict(meta("closure"), def_id=0, src={"Closure": {"info": info}},
                         kind={"Struct": [{"ty": fn(1)}]})
        args = {"Adt": {"id": "Tuple", "generics": {"types": []}}}
        self.methods = {(12, 0): [0]}
        self.functions = [
            dict(meta("closure::call_once"), signature=dict(sig, inputs=[adt(0), args])),
            dict(meta("inner"), signature=sig)]
        self.c = SimpleNamespace(resolve=lambda x: x, functions=self.functions, types=[self.item])

    def collect(self, ty):
        return support.callbacks(self.c, self.methods, {"args": [{"Copy": {"ty": ty}}]})

    def test_capture(self):
        self.assertEqual(self.collect(adt(0)), {0, 1})

    def test_iterator(self):
        self.c.types.append(dict(meta("Iterator"), def_id=1, kind="Opaque", src={}))
        self.c.types[1]["item_meta"]["name"].append({
            "Instantiated": {"skip_binder": {"types": [adt(0)]}}})
        self.assertEqual(self.collect(adt(1)), {0, 1})

    def test_missing_impl(self):
        self.methods.clear()
        with self.assertRaisesRegex(ValueError, "unresolved closure"):
            self.collect(adt(0))

    def test_ambiguous_impl(self):
        self.methods[12, 0].append(1)
        with self.assertRaisesRegex(ValueError, "unresolved closure"):
            self.collect(adt(0))

    def test_receiver(self):
        self.functions[0]["signature"]["inputs"][0] = adt(1)
        with self.assertRaisesRegex(ValueError, "closure receiver"):
            self.collect(adt(0))

    def test_missing_shim(self):
        self.item["src"]["Closure"]["info"]["kind"] = "FnMut"
        with self.assertRaisesRegex(ValueError, "closure call mode"):
            self.collect(adt(0))

    def test_pointer(self):
        with self.assertRaisesRegex(ValueError, "unresolved callback type"):
            self.collect({"FnPtr": {}})


if __name__ == "__main__":
    unittest.main()
