"""Mutations of the public calling convention and proof declaration checks."""

import sys
from types import SimpleNamespace
import unittest

sys.dont_write_bytecode = True
from hayate_rust import entry_abi, proof_memory


def record(i):
    return {"Adt": {"id": {"Adt": i}}}


def borrow(ty):
    return {"Ref": ["Erased", ty, "Shared"]}


def declaration(i, name, kind):
    return {"def_id": i, "item_meta": {"name": [
        {"Ident": [x, 0]} for x in name.split("::")]}, "kind": kind}


def variant(i, name, ty):
    return {"id": i, "name": name, "fields": [{"ty": ty}],
            "discriminant": {"Scalar": {"Signed": ["Isize", str(i)]}}}


def pair(x, y):
    return {"Adt": {"id": "Tuple", "generics": {"types": [x, y]}}}


def vector(i, ty):
    d = declaration(i, "alloc::vec::Vec", {})
    d["item_meta"]["name"].append({"Instantiated": {
        "skip_binder": {"types": [ty, "alloc::alloc::Global"]}}})
    return d


class EntryTest(unittest.TestCase):
    def setUp(self):
        unit = {"Adt": {"id": "Tuple", "generics": {"types": []}}}
        self.variants = [variant(0, "Ok", unit), variant(1, "Err", record(11))]
        self.types = {10: declaration(10, "core::result::Result", {"Enum": self.variants})}
        for i, (name, fields) in entry_abi.RECORDS.items():
            self.types[i] = declaration(i, name, {"Struct": [{"name": n} for n in fields]})
        self.types[13]["kind"]["Struct"][0]["ty"] = borrow(record(0))
        self.types[13]["kind"]["Struct"][1]["ty"] = record(50)
        self.types[50]["kind"]["Struct"][0]["ty"] = record(4)
        for i, f in enumerate(self.types[6]["kind"]["Struct"]):
            f["ty"] = record(2) if i % 2 else borrow({"Slice": record(2)})
        usize = {"Literal": {"UInt": "Usize"}}
        self.types[19] = vector(19, record(2))
        self.types[58] = vector(58, pair(record(19), record(2)))
        self.types[59] = vector(59, pair(record(60), record(60)))
        self.types[61] = vector(61, usize)
        self.wires = [variant(0, "ProgramInput", usize), variant(1, "GateOutput", usize)]
        self.types[60] = declaration(60, entry_abi.PUBLIC + "WireRef", {"Enum": self.wires})
        for f, i in zip(self.types[16]["kind"]["Struct"], (58, 59, 61, 58), strict=True):
            f["ty"] = record(i)
        self.c = SimpleNamespace(resolve=lambda ty: ty, types=self.types, ty_name=lambda x: x)
        self.functions = {}
        for suffix, (target, stmt, proof) in entry_abi.SURFACES.items():
            arg = {"Slice": record(6)} if isinstance(stmt, tuple) else record(stmt)
            for name in (target, "call" + suffix, "serve" + suffix, "callReady" + suffix):
                first = [13] if name.startswith(("serve", "callReady")) else [0, 4]
                inputs = [borrow(record(x)) for x in first] + [borrow(arg), borrow(record(proof))]
                self.functions[name] = {"signature": {"inputs": inputs, "output": record(10)}}

    def check(self):
        entry_abi.check(self.c, self.functions)

    def test_supported(self):
        self.check()

    def test_substituted_proof(self):
        self.functions["servePrefix"]["signature"]["inputs"][2] = borrow(record(14))
        with self.assertRaisesRegex(ValueError, "entry arguments"):
            self.check()

    def test_slice_as_record(self):
        self.functions["batch16"]["signature"]["inputs"][2] = borrow(record(6))
        with self.assertRaisesRegex(ValueError, "entry arguments"):
            self.check()

    def test_moved_key(self):
        self.functions["callWired"]["signature"]["inputs"][1] = record(4)
        with self.assertRaisesRegex(ValueError, "shared reference"):
            self.check()

    def test_mutable_ready(self):
        self.functions["callReadyDirect"]["signature"]["inputs"][0]["Ref"][2] = "Mut"
        with self.assertRaisesRegex(ValueError, "shared reference"):
            self.check()

    def test_result_substitution(self):
        self.functions["v17"]["signature"]["output"] = record(11)
        with self.assertRaisesRegex(ValueError, "entry return"):
            self.check()

    def test_ready_fields(self):
        self.types[13]["kind"]["Struct"][1]["ty"] = record(4)
        with self.assertRaisesRegex(ValueError, "prepared fields"):
            self.check()

    def test_program_order(self):
        self.types[16]["kind"]["Struct"].reverse()
        with self.assertRaisesRegex(ValueError, "field order"):
            self.check()

    def test_coefficient_slice(self):
        self.types[6]["kind"]["Struct"][2]["ty"] = borrow(record(2))
        with self.assertRaisesRegex(ValueError, "coefficient slice"):
            self.check()

    def test_wire_size(self):
        self.wires[0]["fields"][0]["ty"] = {"Literal": {"UInt": "U32"}}
        with self.assertRaisesRegex(ValueError, "reference index"):
            self.check()

    def test_gate_variant(self):
        self.wires[1]["discriminant"]["Scalar"]["Signed"][1] = "0"
        with self.assertRaisesRegex(ValueError, "reference tag"):
            self.check()

    def test_ciphertext_pair(self):
        self.types[58] = vector(58, pair(record(19), record(3)))
        with self.assertRaisesRegex(ValueError, "ciphertext coefficients"):
            self.check()

    def test_success_tag(self):
        self.variants[0]["discriminant"]["Scalar"]["Signed"][1] = "1"
        with self.assertRaisesRegex(ValueError, "result tag"):
            self.check()

    def test_non_unit_payload(self):
        self.variants[0]["fields"][0]["ty"]["Adt"]["generics"]["types"].append(record(7))
        with self.assertRaisesRegex(ValueError, "expected unit"):
            self.check()

    def test_error_payload(self):
        self.variants[1]["fields"][0]["ty"] = record(10)
        with self.assertRaisesRegex(ValueError, "result payload"):
            self.check()

    def test_primitive_declaration(self):
        self.types[47] = declaration(47, "algebra::goldilocks::Goldilocks", "Opaque")
        with self.assertRaisesRegex(ValueError, "Goldilocks declaration"):
            proof_memory.Writers(self.c, None).kind(record(47))

    def test_misindexed_type(self):
        self.types[77] = declaration(5, "pcs::utils::hash::Digest512", {})
        with self.assertRaisesRegex(ValueError, "misindexed proof declaration"):
            proof_memory.Writers(self.c, None).kind(record(77))

    def test_marker_storage(self):
        self.types[37] = declaration(37, "core::marker::PhantomData", {"Struct": [record(11)]})
        with self.assertRaisesRegex(ValueError, "proof marker"):
            proof_memory.Writers(self.c, None).kind(record(37))


class ScalarTest(unittest.TestCase):
    gold = "pub struct Goldilocks(u64);"
    extension = "pub struct BinomialExtensionField<F, const D: usize> { pub(crate) value: [F; D], }"

    def test_supported(self):
        entry_abi.check_scalars(self.gold, self.extension)

    def test_changed_width(self):
        with self.assertRaisesRegex(ValueError, "Goldilocks storage"):
            entry_abi.check_scalars(self.gold.replace("64", "32"), self.extension)

    def test_extra_field(self):
        with self.assertRaisesRegex(ValueError, "extension storage"):
            entry_abi.check_scalars(self.gold, self.extension.replace("}", "extra: u32, }"))


if __name__ == "__main__":
    unittest.main()
