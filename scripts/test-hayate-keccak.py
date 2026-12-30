"""Mutation checks for const generic parameters and the release call graph."""
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest

sys.dont_write_bytecode = True
from hayate_rust import keccak as k


def blocks(calls):
    out = []
    for i, ident in enumerate(calls):
        call = {"func": {"Regular": {"kind": ident}}}
        out.append({"terminator": {"kind": {"Call": {"call": call, "target": i+1}}}})
    return SimpleNamespace(blocks=out + [{"terminator": {"kind": "Return"}}])


class KeccakTest(unittest.TestCase):
    def setUp(self):
        report = Path(__file__).with_name("hayate_rust") / "projected-keccak.txt"
        self.defs = {}
        for line in report.read_text().splitlines():
            if line and line[0].isdecimal():
                i, signature = line.split(" ", 1)
                name = signature.removeprefix("unsafe ").split("(")[0]
                self.defs[int(i)] = SimpleNamespace(definition=name)
        meta = {"name": [{"Ident": [x, 0]} for x in (k.PREFIX + "RC").split("::")]}
        n = {"ty": {"Literal": {"UInt": "Usize"}},
             "kind": {"Literal": {"Scalar": {"Unsigned": ["Usize", "24"]}}}}
        ty = {"Array": [{"Literal": {"UInt": "U64"}}, n]}
        fn = {"kind": {"Fun": {"Regular": 896}}}
        self.rc = {"item_meta": meta, "value": {"kind": {"Call": [fn, []]}}, "ty": ty}
        initializer = {"item_meta": meta,
                       "signature": {"is_unsafe": False, "inputs": [], "output": ty}}
        self.crate = SimpleNamespace(mod={"global_decls": {203: self.rc}},
                                     functions={896: initializer}, resolve=lambda x: x)
        self.calls = {735: [743, 805, 806, *range(807, 834)], 807: [849], 832: [874], 896: []}
        self.calls.update({808+i: [850+i] for i in range(24)})

    def check(self):
        k.check_names(self.defs)
        k.graph(self.crate, lambda c, name, i: (blocks(self.calls[i]), None),
                lambda c, value: value)

    def test_inventory(self):
        self.check()

    def test_specializations(self):
        for i in [805, 849, 874, *range(808, 832), *range(850, 874)]:
            with self.subTest(id=i):
                previous = self.defs[i].definition
                self.defs[i].definition = previous.split("<")[0] + "<0i32>"
                with self.assertRaisesRegex(ValueError, "monomorphization"):
                    self.check()
                self.defs[i].definition = previous

    def test_wrong_intrinsic(self):
        for left, right in [(807, 832), (808, 825)]:
            self.calls[left], self.calls[right] = self.calls[right], self.calls[left]
            with self.assertRaisesRegex(ValueError, "wrapper"):
                self.check()
            self.calls[left], self.calls[right] = self.calls[right], self.calls[left]

    def test_extra_callee(self):
        self.calls[735].append(999)
        with self.assertRaisesRegex(ValueError, "permutation callees"):
            self.check()

    def test_wrong_initializer(self):
        self.rc["value"]["kind"]["Call"][0]["kind"]["Fun"]["Regular"] = 897
        with self.assertRaisesRegex(ValueError, "round constants"):
            self.check()

    def test_short_table(self):
        self.rc["ty"]["Array"][1]["kind"]["Literal"]["Scalar"]["Unsigned"][1] = "23"
        with self.assertRaisesRegex(ValueError, "round constants"):
            self.check()


if __name__ == "__main__":
    unittest.main()
