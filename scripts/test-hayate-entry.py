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
        self.c = SimpleNamespace(resolve=lambda ty: ty, types=self.types)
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
