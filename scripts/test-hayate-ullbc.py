"""Reader checks for the typed release ULLBC projection."""
import sys
from types import SimpleNamespace
import unittest

sys.dont_write_bytecode = True
from hayate_rust import block_depth, borrow_paths, prime, return_needs, ullbc as ir
from hayate_rust.project import find_cons, rebase_types


def slot(i, t=24):
    return {"kind": {"Local": i}, "ty": {"Deduplicated": t}}


def literal(n, width="Usize"):
    return {"kind": {"Literal": {"Scalar": {"Unsigned": [width, n]}}},
            "ty": {"HashConsedValue": [24, {}]}}


def projection(p):
    return {"kind": {"Projection": [slot(1), p]}, "ty": {"Deduplicated": 25}}


class PrimeViews(unittest.TestCase):
    def test_associated_constant_owner(self):
        owner = {"skip_binder": {"Literal": {"UInt": "U64"}}}
        name = [{"Ident": ["core", 0]}, {"Ident": ["num", 0]},
                {"Impl": {"Ty": owner}}, {"Ident": ["BITS", 0]}]
        ty = {"Literal": {"UInt": "U32"}}
        d = {"item_meta": {"name": name}, "ty": ty,
             "value": {"kind": {"Call": [{"kind": {"Fun": {"Regular": 0}}}, []]}}}
        fn = {"item_meta": {"name": name}, "signature": {"inputs": [], "output": ty}}
        c = SimpleNamespace(resolve=lambda t: t, mod={"global_decls": [d]}, functions=[fn])
        prime.primitive(c, 0, 0, "u64", "BITS", "u32")
        owner["skip_binder"] = ty
        with self.assertRaisesRegex(ValueError, "primitive constant"):
            prime.primitive(c, 0, 0, "u64", "BITS", "u32")

    def test_plan_record_order(self):
        fields = [{"name": n, "ty": {"Literal": {"UInt": "U64"}}} for n in ["x0", "x1"]]
        decl = {"item_meta": {"name": [{"Ident": ["digits", 0]}]}, "kind": {"Struct": fields}}
        c = SimpleNamespace(resolve=lambda t: t, types=[decl])
        expected = [("x0", "u64"), ("x1", "u64")]
        prime.plan_fields(c, 0, "digits", expected)
        fields.reverse()
        with self.assertRaisesRegex(ValueError, "record fields"):
            prime.plan_fields(c, 0, "digits", expected)

    def test_wide_shift_view(self):
        count = {"kind": {"Literal": {"Scalar": {"Signed": ["I32", "64"]}}},
                 "ty": {"Literal": {"Int": "I32"}}}
        expr = {"BinaryOp": [{"Shr": "Wrap"}, {"Move": slot(1)}, {"Const": count}]}
        step = {"kind": {"Assign": [slot(2), expr]}}
        block = {"statements": [step], "terminator": {"kind": "Return"}}
        f = SimpleNamespace(key="mulCarry", full_name="concrete_ntt::mul", blocks=[block])
        c = SimpleNamespace(resolve=lambda t: t)
        result = prime.lower(c, f)
        self.assertEqual(result.blocks[0]["statements"][0]["kind"]["Assign"][1]["BinaryOp"]
                         [2]["Const"]["kind"]["Literal"]["Scalar"], {"Unsigned": ["U32", "64"]})
        self.assertIn("Signed", count["kind"]["Literal"]["Scalar"])
        for amount in ("-1", "63", "128"):
            count["kind"]["Literal"]["Scalar"]["Signed"][1] = amount
            with self.assertRaisesRegex(ValueError, "transform shift"):
                prime.lower(c, f)

    def test_fast_call_layout(self):
        ty = {"Adt": {"id": {"Adt": 0}}}
        variant = {"field_offsets": [0, 0], "uninhabited": False, "tagger": []}
        info = {"size": 64, "align": 8, "uninhabited": False, "variant_layouts": [variant]}
        entry = {"key": "x86_64-unknown-linux-gnu", "value": info}
        decl = {"kind": {"Union": []}, "layout": [entry]}
        c = SimpleNamespace(resolve=lambda t: t, mod={"type_decls": [decl]})
        args = (c, ty, 64, 8, [0, 0])
        self.assertEqual(prime.layout(*args), decl["kind"])
        for obj, key, other in [
                (info, "align", 4), (info, "size", 48), (info, "uninhabited", True),
                (variant, "field_offsets", [0, 8]), (variant, "tagger", [1]),
                (entry, "key", "i686-unknown-linux-gnu"), (decl, "layout", [entry, entry])]:
            with self.subTest(key=key):
                old, obj[key] = obj[key], other
                with self.assertRaisesRegex(ValueError, "layout"):
                    prime.layout(*args)
                obj[key] = old

    def test_only_active_pad_field_can_be_erased(self):
        ty = {"Adt": {"id": {"Adt": 0}}}
        c = SimpleNamespace(resolve=lambda t: t)
        f = SimpleNamespace(key="packDepth", locals=[{"ty": ty}] * 6)
        lhs = {"kind": {"Local": 4}, "ty": ty}
        move = {"Move": {"kind": {"Local": 5}, "ty": ty}}
        for active, fields in [(1, [move]), (0, []), (0, [move, move])]:
            rhs = {"Aggregate": [{"Adt": [ty["Adt"], None, active]}, fields]}
            with self.assertRaisesRegex(ValueError, "union initialization"):
                prime.padded(c, f, lhs, rhs, "fixture", None)

    def test_register_bit_casts(self):
        def view(a, b, types):
            c = SimpleNamespace(resolve=lambda t: t)

            def ty(name):
                if name in ("u64", "u32"):
                    return {"Literal": {"UInt": name.upper()}}
                return {"Adt": {"id": {"Adt": 0 if name == a else 1},
                                "generics": {"trait_refs": [], "types": [], "const_generics": []}}}

            c.types = [{"item_meta": {"name": [{"Ident": [s, 0]} for s in name.split("::")]}}
                       for name in (a, b)]
            return prime.bit_view(c, {"ty": ty(b)}, {"Transmute": list(map(ty, types))},
                                  {"Move": {"ty": ty(a)}})

        pair = (prime.U4, prime.REGISTER)
        self.assertEqual(view(*pair, list(pair)), pair)
        self.assertRaises(ValueError, view, *pair, list(reversed(pair)))
        self.assertRaises(ValueError, view, "u64", "u32", ["u64", "u32"])

    def test_word_cast_keeps_every_bit(self):
        c = SimpleNamespace(resolve=lambda t: t)
        op = {"Scalar": [{"UInt": "U64"}, {"Int": "I64"}]}
        dst = {"ty": {"Literal": {"Int": "I64"}}}
        x = {"Const": {"ty": {"Literal": {"UInt": "U64"}}}}
        self.assertEqual(prime.bit_view(c, dst, op, x), ("u64", "i64"))
        op["Scalar"][1] = {"Int": "I32"}
        self.assertRaises(ValueError, prime.bit_view, c, dst, op, x)

    def test_wrong_modulus_shift(self):
        def slot_number(i):
            return {"kind": {"Local": i}}

        shift = prime.constant("I32", 64)
        cast = {"Cast": {"Scalar": [{"Int": "I32"}, {"UInt": "U32"}]}}
        move = {"Move": slot_number(4)}
        writes = [[slot_number(4), {"UnaryOp": [cast, shift]}],
                  [slot_number(5), {"BinaryOp": ["Lt", move, prime.constant("U32", 128)]}]]
        edge = {"target": 2, "assert": {"cond": {"Move": slot_number(5)}, "expected": True}}
        block = {"statements": [{"kind": {"Assign": x}} for x in writes],
                 "terminator": {"kind": {"Assert": edge}}}
        # A valid block must reach the next guard. Changing just the shift
        # must stop the check before that block.
        with self.assertRaisesRegex(ValueError, "modulus assignments.*, 1"):
            prime.check_modulus([block, {}, {"statements": []}])
        shift["Const"]["kind"]["Literal"]["Scalar"]["Signed"][1] = "63"
        with self.assertRaisesRegex(ValueError, "modulus assignments.*, 0"):
            prime.check_modulus([block])


class InternedTypes(unittest.TestCase):
    def test_move_entire_table(self):
        def crate(first):
            obj = [{"HashConsedValue": [first, {"ty": {"Deduplicated": first + 3}}]},
                   {"HashConsedValue": [first + 3, ["word", {"Deduplicated": first}]]},
                   {"index": 401, "ty": {"Deduplicated": first}}]
            table = {}
            find_cons(obj, table)
            return SimpleNamespace(mod=obj, ids=table)

        c = crate(401)
        for base in (400, 402, 401):
            rebase_types(c, base)
            self.assertEqual(c, crate(base))

    def test_dangling_type(self):
        for bad in (399, 402, "401", True):
            c = SimpleNamespace(mod=[{"HashConsedValue": [401, {}]}, {"Deduplicated": bad}],
                                ids={401: {}})
            self.assertRaises(ValueError, rebase_types, c, 400)


class ReturnNeeds(unittest.TestCase):
    @staticmethod
    def block(kind, sets=False):
        statements = [{"kind": {"Assign": [slot(0), {}]}}] if sets else []
        return {"statements": statements, "terminator": {"kind": kind}}

    def test_cleanup_diamond(self):
        f = SimpleNamespace(key="branch", blocks=[
            self.block({"Switch": {"targets": {"If": [1, 2]}}}),
            self.block({"Goto": {"target": 3}}, True),
            self.block({"Goto": {"target": 3}}, True),
            self.block({"Drop": {"target": 4}}),
            self.block("Return"),
        ])
        gates = {}
        roots = return_needs.rejects(f, gates, {0})
        self.assertEqual(roots, {3})
        return_needs.tails(f, gates, roots)
        self.assertEqual(gates, {0: ".never", 1: ".never", 2: ".never", 3: ".ok 0", 4: ".ok 0"})
        self.assertRaisesRegex(ValueError, "conflicting return", return_needs.tails, f, gates, {2})

    def test_local_at_join(self):
        f = SimpleNamespace(key="join", blocks=[
            self.block({"Goto": {"target": 2}}), self.block({"Goto": {"target": 2}}),
            self.block({"Call": {"target": 3}}), self.block("Return"),
        ])
        gates = {}
        for j in [0, 1]:
            return_needs.through_jumps(f, gates, j, 17)
        self.assertEqual(gates, {0: ".ok 17", 1: ".ok 17", 2: ".ok 17"})


class ResultOperation(unittest.TestCase):
    @staticmethod
    def adt(decl):
        return {"Adt": {"id": {"Adt": decl}}}

    def setUp(self):
        self.name = "map_err"
        self.c = SimpleNamespace(resolve=lambda t: t, types={3: {"kind": {"Struct": []}}},
                                 callee=lambda inv: "core::result::impl::" + self.name)
        self.sig = {"inputs": [self.adt(1), self.adt(3)], "output": self.adt(2)}
        self.inv = {"args": [{"Move": {"ty": self.adt(1)}}, {}], "dest": {"ty": self.adt(2)}}

    def verify(self):
        parts = [{"Ident": [s, 0]} for s in self.c.callee(self.inv).split("::")]
        decl = {"signature": self.sig, "item_meta": {"name": parts}}
        return ir.result_op(self.c, decl, self.inv, ())

    def test_mapper(self):
        self.assertEqual(self.verify(), ".mapErr 1 2")
        self.name = "map"
        self.assertEqual(self.verify(), ".map 1 2")
        self.c.types[3]["kind"]["Struct"].append({})
        self.assertRaisesRegex(ValueError, "captured Result mapper", self.verify)

    def test_branch(self):
        self.name = "branch"
        self.inv["args"].pop()
        self.sig["inputs"].pop()
        self.c.types[2] = {"kind": {"Enum": [{}, {"fields": [{"ty": self.adt(4)}]}]}}
        self.assertEqual(self.verify(), ".branch 1 2 4")
        self.inv["dest"]["ty"] = self.adt(1)
        self.assertRaisesRegex(ValueError, "Result destination", self.verify)

    def test_expect(self):
        self.name = "expect"
        self.assertEqual(self.verify(), ".expect 1")
        self.sig["inputs"][0] = self.adt(5)
        self.assertRaisesRegex(ValueError, "Result receiver", self.verify)
        self.inv["args"][0] = {"Copy": {"ty": self.adt(5)}}
        self.assertRaisesRegex(ValueError, "Result arguments", self.verify)


class TableOperation(unittest.TestCase):
    def setUp(self):
        self.word = {"Literal": {"UInt": "Usize"}}
        self.flag = {"Literal": "Bool"}
        self.slice = {"Ref": [0, {"Slice": self.word}, "Shared"]}
        self.sig = {"abi": "Rust", "is_unsafe": False, "is_variadic": False,
                    "inputs": [self.slice, self.word], "output": self.flag}
        self.c = SimpleNamespace(resolve=lambda t: t)

    def test_signature(self):
        def validate():
            ir.table_signature(self.c, self.sig, ["&[usize]", "usize"], "bool")

        validate()
        self.slice["Ref"][0] = 1
        validate()
        self.slice["Ref"][2] = "Mut"
        self.assertRaisesRegex(ValueError, "table arguments", validate)
        self.slice["Ref"][2] = "Shared"
        self.sig["inputs"].reverse()
        self.assertRaisesRegex(ValueError, "table arguments", validate)
        self.sig["inputs"].reverse()
        self.sig["output"] = self.word
        self.assertRaisesRegex(ValueError, "path result", validate)
        self.sig["is_variadic"] = True
        self.assertRaisesRegex(ValueError, "table ABI", validate)

    def test_slice_metadata(self):
        length = "core::slice::impl::len"
        empty = "core::slice::impl::is_empty"
        sig = dict(self.sig, inputs=[self.slice])
        ir.slice_signature(self.c, sig, empty)
        self.assertRaisesRegex(ValueError, "slice result", ir.slice_signature, self.c, sig, length)
        sig["output"] = self.word
        ir.slice_signature(self.c, sig, length)
        self.assertRaisesRegex(ValueError, "slice result", ir.slice_signature, self.c, sig, empty)
        sig["inputs"].append(self.word)
        self.assertRaisesRegex(ValueError, "slice arity", ir.slice_signature, self.c, sig, length)
        sig["inputs"].pop()
        self.slice["Ref"][2] = "Mut"
        self.assertRaisesRegex(ValueError, "shared slice", ir.slice_signature, self.c, sig, length)
        sig["inputs"] = [self.word]
        self.assertRaisesRegex(ValueError, "shared slice", ir.slice_signature, self.c, sig, length)
        sig["is_unsafe"] = True
        self.assertRaisesRegex(ValueError, "slice ABI", ir.slice_signature, self.c, sig, length)

    def test_layout(self):
        fields = [{"name": "heights", "ty": self.slice}, {"name": "lifted", "ty": self.flag}]
        self.c.types = {1108: {"kind": {"Struct": fields}}}
        args = self.c, 1108, ir.TABLE_FIELDS[-2:]
        ir.table_fields(*args)
        fields.reverse()
        self.assertRaisesRegex(ValueError, "table layout", ir.table_fields, *args)
        fields.reverse()
        fields[0]["name"] = "members"
        self.assertRaisesRegex(ValueError, "table layout", ir.table_fields, *args)
        fields[0]["name"] = "heights"
        self.slice["Ref"][1]["Slice"] = self.flag
        self.assertRaisesRegex(ValueError, "table layout", ir.table_fields, *args)


class FixedSerializers(unittest.TestCase):
    def setUp(self):
        self.c = SimpleNamespace(resolve=lambda t: t)
        self.byte = {"Literal": {"UInt": "U8"}}
        self.word = {"Literal": {"UInt": "Usize"}}
        self.buf = {"Ref": [1, {"Slice": self.byte}, "Mut"]}
        self.sig = {"abi": "Rust", "is_unsafe": False, "is_variadic": False,
                    "inputs": [self.buf], "output": self.word}

    def test_writable_bytes(self):
        def validate():
            ir.fixed_signature(self.c, self.sig, ["&mut [u8]"], "usize", None)

        validate()
        self.buf["Ref"][0] = 2
        validate()
        self.buf["Ref"][2] = "Shared"
        self.assertRaisesRegex(ValueError, "serializer arguments", validate)
        self.buf["Ref"][2] = "Mut"
        self.buf["Ref"][1] = {"Slice": self.word}
        self.assertRaisesRegex(ValueError, "serializer arguments", validate)
        self.buf["Ref"][1] = {"Slice": self.byte}
        self.sig["output"] = self.byte
        self.assertRaisesRegex(ValueError, "serializer return", validate)
        self.sig["is_variadic"] = True
        self.assertRaisesRegex(ValueError, "serializer ABI", validate)

    def test_range_prefix(self):
        length = dict(literal("2048"), ty=self.word)
        self.sig["inputs"] = [{"Ref": [3, {"Array": [self.byte, length]}, "Shared"]}]
        self.sig["output"] = {"Ref": [4, {"Slice": self.byte}, "Shared"]}

        def validate():
            ir.fixed_signature(self.c, self.sig, ["&[u8;2048]"], "&[u8]", None)

        validate()
        length["kind"]["Literal"]["Scalar"]["Unsigned"][1] = "2047"
        self.assertRaisesRegex(ValueError, "serializer arguments", validate)
        length["kind"]["Literal"]["Scalar"]["Unsigned"][1] = "2048"
        self.sig["output"]["Ref"][2] = "Mut"
        self.assertRaisesRegex(ValueError, "serializer return", validate)

    def test_fixed_layouts(self):
        self.assertEqual(len(ir.FIXED_VALUES), 7)
        tags = set()
        for key in ir.FIXED_VALUES:
            spec = ir.fixed_calls(key)
            self.assertIn("::Varint,", spec[2][3])
            self.assertEqual(spec[4][2], [spec[2][3]])
            self.assertIn("::Fixint,", spec[4][3])
            self.assertEqual(spec[7][2], [spec[13][2][0], "&mut [u8]", spec[4][3]])
            self.assertEqual(spec[13][2][1], spec[4][3])
            self.assertEqual(spec[9][2], ["&[u8;2048]", "core::ops::range::RangeTo<usize>"])
            self.assertEqual(spec[9][3], "&[u8]")
            tags.update([spec[7][0], spec[13][0]])
        self.assertEqual(len(tags), 14)
        self.assertNotEqual(ir.FIXED_VALUES["helper97"][2], ir.FIXED_VALUES["helper112"][2])


class HashOperation(unittest.TestCase):
    @staticmethod
    def declaration(name, kind):
        path = [{"Ident": [s, 0]} for s in name.split("::")]
        return {"item_meta": {"name": path}, "kind": kind}

    @staticmethod
    def adt(i):
        return {"Adt": {"id": {"Adt": i}}}

    def setUp(self):
        self.byte = {"Literal": {"UInt": "U8"}}
        self.word = {"Literal": {"UInt": "Usize"}}
        self.unit = {"Adt": {"id": "Tuple", "generics": {"types": []}}}
        self.array = [self.byte, dict(literal("64"), ty=self.word)]
        h = "pcs::utils::hash::"
        types = {
            5: self.declaration(h + "Digest512", {"Struct": [
                {"name": None, "ty": {"Array": self.array}}]}),
            12: self.declaration(h + "Shake256Hash", {"Struct": [
                {"name": "inner", "ty": self.adt(38)}]}),
            38: self.declaration("digest::core_api::wrapper::CoreWrapper", "Opaque"),
            128: self.declaration(h + "Blake3Hash", {"Struct": [
                {"name": "inner", "ty": self.adt(285)}]}),
            285: self.declaration("blake3::Hasher", "Opaque"),
        }
        self.core = {"name": "sha3::Shake256Core"}
        types[38]["item_meta"]["name"].append(
            {"Instantiated": {"skip_binder": {"types": [self.core]}}})
        self.c = SimpleNamespace(resolve=lambda t: t, types=types, ty_name=lambda t: t["name"])
        self.sig = {"is_unsafe": False, "abi": "Rust", "is_variadic": False}
        self.receiver = {"Ref": [0, self.adt(12), "Mut"]}

    def verify(self, name, args, out):
        return ir.hash_signature(self.c, dict(self.sig, inputs=args, output=out),
                                 "pcs::utils::hash::" + name)

    def test_digest_helpers(self):
        flag = {"Literal": "Bool"}
        buf = {"Ref": [0, {"Array": self.array}, "Shared"]}
        word = {"Literal": {"UInt": "U32"}}
        le = {"Array": [self.byte, dict(literal("4"), ty=self.word)]}

        def check(d, inputs, out):
            name = ir.DIGEST_HELPERS[d][0]
            fun = self.declaration(name, None)
            sig = dict(self.sig, inputs=inputs, output=out)
            fun.update(def_id=d, signature=sig)
            self.c.functions = {d: fun}
            self.c.callee = lambda _: name
            fn = {"Regular": {"kind": {"Fun": {"Regular": d}}}}
            inv = {"func": fn, "args": [{"Move": {"ty": t}} for t in inputs],
                   "dest": {"ty": out}}

            def validate():
                ir.digest_call(self.c, inv, d)

            validate()
            inv["dest"]["ty"] = self.byte
            self.assertRaisesRegex(ValueError, "helper operands", validate)
            inv["dest"]["ty"] = out
            inv["args"][0]["Move"]["ty"] = self.word
            self.assertRaisesRegex(ValueError, "helper operands", validate)
            sig["is_unsafe"] = True
            self.assertRaisesRegex(ValueError, "helper ABI", validate)
            sig["is_unsafe"] = False
            sig["inputs"] = [self.word]
            self.assertRaisesRegex(ValueError, "helper signature", validate)
            fn["Regular"]["kind"]["Fun"]["Regular"] = d + 1
            self.assertRaisesRegex(ValueError, "helper target", validate)

        check(2937, [word], le)
        check(2116, [buf, buf], flag)
        self.array[1]["kind"]["Literal"]["Scalar"]["Unsigned"][1] = "32"
        self.assertRaisesRegex(ValueError, "helper signature", check, 2116, [buf, buf], flag)

    def test_owner(self):
        self.assertEqual(self.verify("Hash::new", [], self.adt(12)), ("shake", "new", 12, 38))
        self.assertEqual(self.verify("Hash::new", [], self.adt(128)), ("blake", "new", 128, 285))
        self.core["name"] = "sha3::Shake128Core"
        self.assertRaisesRegex(ValueError, "SHAKE256 core", self.verify, "Hash::new", [], self.adt(12))
        self.c.types[12]["kind"]["Struct"][0]["ty"] = self.adt(285)
        self.assertRaisesRegex(ValueError, "hasher engine", self.verify, "Hash::new", [], self.adt(12))

    def test_update(self):
        name = "impl::update_hash_value"
        data = {"Ref": [1, {"Slice": self.byte}, "Shared"]}
        args = [self.receiver, data]
        self.assertEqual(self.verify(name, args, self.unit), ("shake", "update", 12, 38))
        self.assertRaisesRegex(ValueError, "hasher update output", self.verify, name, args, self.byte)
        data["Ref"][1] = {"Slice": self.word}
        self.assertRaisesRegex(ValueError, "hasher input bytes", self.verify, name, args, self.unit)
        self.receiver["Ref"][2] = "Shared"
        self.assertRaisesRegex(ValueError, "hasher receiver", self.verify, name, args, self.unit)

    def test_reset(self):
        args = ("impl::output_reset", [self.receiver], self.adt(5))
        self.assertEqual(self.verify(*args), ("shake", "reset", 12, 38))
        self.array[1] = dict(literal("32"), ty=self.word)
        self.assertRaisesRegex(ValueError, "digest byte layout", self.verify, *args)
        self.c.types[5]["kind"]["Struct"].append({})
        self.assertRaisesRegex(ValueError, "digest fields", self.verify, *args)


class VectorOperation(unittest.TestCase):
    def setUp(self):
        self.word = {"Literal": {"UInt": "Usize"}}
        self.byte = {"Literal": {"UInt": "U8"}}
        self.unit = {"Adt": {"id": "Tuple", "generics": {"types": []}}}
        self.vec = {"Adt": {"id": {"Adt": 6}}}
        self.types = [self.byte, {"name": "alloc::alloc::Global"}]
        args = {"Instantiated": {"skip_binder": {"types": self.types}}}
        self.c = SimpleNamespace(resolve=lambda t: t, types={6: {"item_meta": {"name": [args]}}},
                                 ty_name=lambda t: "alloc::vec::Vec" if t == self.vec else t.get("name"),
                                 callee=lambda _: ir.VEC + self.op)
        self.sig = {"abi": "Rust", "is_unsafe": False, "is_variadic": False}

    @staticmethod
    def ref(t, kind="Shared", region=0):
        return {"Ref": [region, t, kind]}

    def method(self, op, args, dest):
        self.op = op
        self.sig.update(inputs=args, output=dest)
        self.inv = {"args": [{"Move": {"ty": x}} for x in args], "dest": {"ty": dest}}

    def verify(self):
        parts = [{"Ident": [s, 0]} for s in self.c.callee(self.inv).split("::")]
        return ir.vector_op(self.c, {"signature": self.sig, "item_meta": {"name": parts}},
                            self.inv, ())

    def test_vector_borrow(self):
        self.method("deref", [self.ref(self.vec)], self.ref({"Slice": self.byte}))
        self.assertEqual(self.verify(), "deref")
        self.sig["output"] = self.ref({"Slice": self.word})
        self.assertRaisesRegex(ValueError, "vector element", self.verify)
        self.sig["output"] = self.ref({"Slice": self.byte}, region=1)
        self.assertRaisesRegex(ValueError, "vector borrow", self.verify)
        self.sig["output"] = self.ref({"Slice": self.byte}, "Mut")
        self.assertRaisesRegex(ValueError, "vector borrow", self.verify)
        self.op = "deref_mut"
        self.assertRaisesRegex(ValueError, "vector receiver", self.verify)

    def test_vector_index(self):
        self.method("index", [self.ref(self.vec), self.word], self.ref(self.byte))
        self.inv["args"][1] = {"Const": {"ty": self.word}}
        self.assertEqual(self.verify(), "index")
        self.inv["args"][1]["Const"]["ty"] = self.byte
        self.assertRaisesRegex(ValueError, "vector operand", self.verify)
        self.sig["inputs"][1] = self.byte
        self.assertRaisesRegex(ValueError, "vector index", self.verify)
        self.method("index", [self.ref(self.vec), {"name": "core::ops::range::Range"}],
                    self.ref({"Slice": self.byte}))
        self.assertIsNone(self.verify())

    def test_vector_push(self):
        self.method("push", [self.ref(self.vec, "Mut"), self.byte], self.unit)
        self.assertEqual(self.verify(), "push")
        self.inv["dest"]["ty"] = self.vec
        self.assertRaisesRegex(ValueError, "vector destination", self.verify)
        self.sig["inputs"][1] = self.word
        self.assertRaisesRegex(ValueError, "vector element", self.verify)
        self.sig["output"] = self.vec
        self.assertRaisesRegex(ValueError, "vector unit", self.verify)

    def test_vector_creation(self):
        self.method("new", [], self.vec)
        self.assertEqual(self.verify(), "new")
        self.method("with_capacity", [self.word], self.vec)
        self.assertEqual(self.verify(), "withCapacity")
        self.sig["inputs"] = [self.byte]
        self.assertRaisesRegex(ValueError, "vector constructor", self.verify)
        self.types[1] = {"name": "local::Global"}
        self.assertRaisesRegex(ValueError, "vector allocator", self.verify)
        self.sig["is_unsafe"] = True
        self.assertRaisesRegex(ValueError, "vector ABI", self.verify)


class WorkerSignature(unittest.TestCase):
    def setUp(self):
        self.word = {"Literal": {"UInt": "Usize"}}
        self.closure = {"Adt": {"id": {"Adt": 17}}}
        self.c = SimpleNamespace(resolve=lambda t: t, ty_name=lambda t: t["name"])
        self.iterator = {"name": "rayon::range::Iter"}
        self.sig = {"inputs": [self.iterator, self.closure], "output": self.word}
        self.worker = {"inputs": [{"Ref": ["Erased", self.closure, "Shared"]},
                                  self.tuple(self.word)], "output": self.word}

    @staticmethod
    def tuple(*fields):
        return {"Adt": {"id": "Tuple", "generics": {"types": list(fields)}}}

    def verify(self):
        return ir.worker_signature(self.c, self.sig, self.worker)

    def test_range_worker(self):
        self.assertIs(self.verify(), False)
        self.worker["inputs"][1] = self.tuple(self.closure)
        self.assertRaisesRegex(ValueError, "range worker index", self.verify)

    def test_enumerated_worker(self):
        self.iterator["name"] = "rayon::iter::enumerate::Enumerate"
        ref = {"Ref": ["Erased", self.word, "Shared"]}
        self.worker["inputs"][1] = self.tuple(self.tuple(self.word, ref))
        self.assertIs(self.verify(), True)
        ref["Ref"][2] = "Mut"
        self.assertRaisesRegex(ValueError, "worker element", self.verify)

    def test_worker_abi(self):
        self.worker["inputs"][0]["Ref"][1] = self.word
        self.assertRaisesRegex(ValueError, "worker receiver", self.verify)
        self.worker["inputs"][0]["Ref"][1] = self.closure
        self.worker["output"] = self.closure
        self.assertRaisesRegex(ValueError, "worker result", self.verify)
        self.worker["output"] = self.word
        self.worker["inputs"][1] = self.tuple(self.word, self.word)
        self.assertRaisesRegex(ValueError, "worker argument tuple", self.verify)


class ParallelInputs(unittest.TestCase):
    def setUp(self):
        self.word = {"Literal": {"UInt": "Usize"}}
        self.c = SimpleNamespace(resolve=lambda t: t, ty_name=lambda t: t["name"], types=[])

    def ty(self, name, *args):
        k = len(self.c.types)
        meta = {"Instantiated": {"skip_binder": {"types": list(args)}}}
        self.c.types.append({"item_meta": {"name": [meta]}})
        return {"name": name, "Adt": {"id": {"Adt": k}}}

    def test_borrow(self):
        vector = self.ty("alloc::vec::Vec", self.word, {})
        ref = {"Ref": ["Erased", vector, "Shared"]}
        sig = {"inputs": [ref], "output": self.ty("rayon::slice::Iter", self.word)}
        ir.producer(self.c, sig, "borrow")
        ref["Ref"][2] = "Mut"
        self.assertRaisesRegex(ValueError, "vector reference", ir.producer, self.c, sig, "borrow")
        ref["Ref"][2] = "Shared"
        sig["output"] = self.ty("rayon::slice::Iter", {"Literal": "Bool"})
        self.assertRaisesRegex(ValueError, "element type", ir.producer, self.c, sig, "borrow")

    def test_enumerate(self):
        src = self.ty("rayon::slice::Iter", self.word)
        name = "rayon::iter::enumerate::Enumerate"
        sig = {"inputs": [src], "output": self.ty(name, src)}
        ir.producer(self.c, sig, "enumerate")
        sig["output"] = self.ty(name, self.ty("rayon::slice::Iter", self.word))
        self.assertRaisesRegex(ValueError, "element type", ir.producer, self.c, sig, "enumerate")

    def test_range(self):
        src = self.ty("core::ops::range::Range", self.word)
        fields = [{"name": n, "ty": self.word} for n in ("start", "end")]
        self.c.types[0]["kind"] = {"Struct": fields}
        sig = {"inputs": [src], "output": self.ty("rayon::range::Iter", self.word)}
        ir.producer(self.c, sig, "range")
        fields.reverse()
        self.assertRaisesRegex(ValueError, "range layout", ir.producer, self.c, sig, "range")
        fields.reverse()
        fields[0]["ty"] = {"Literal": {"UInt": "U32"}}
        self.assertRaisesRegex(ValueError, "range layout", ir.producer, self.c, sig, "range")


class MutablePaths(unittest.TestCase):
    def setUp(self):
        self.word = {"Literal": {"UInt": "Usize"}}
        self.borrow = {"Ref": ["Erased", self.word, "Mut"]}
        self.record = {"Adt": {"id": {"Adt": 0}, "generics": {"types": []}}}
        self.field = {"ty": self.borrow}
        self.item = {"def_id": 0, "kind": {"Struct": [{"ty": self.word}, self.field]}}
        self.c = SimpleNamespace(resolve=lambda t: t, types=[self.item])

    def paths(self, ty):
        return borrow_paths.paths(self.c, ty, ".arg 2")

    def test_owned_and_borrowed_closures(self):
        self.assertEqual(self.paths(self.record), [".field (.arg 2) (.adt 0 none) 1"])
        exclusive = {"Ref": ["Erased", self.record, "Mut"]}
        self.assertEqual(self.paths(exclusive),
                         [".arg 2", ".field (.deref (.arg 2)) (.adt 0 none) 1"])
        self.assertEqual(self.paths({"Ref": ["Erased", self.record, "Shared"]}), [])

    def test_unsupported_layouts(self):
        for ty in ({"Array": [self.borrow, 1]}, {"Ref": ["Erased", self.word, "Unknown"]},
                   {"RawPtr": [self.word, "Mut"]}):
            self.assertRaises(ValueError, self.paths, ty)
        self.item["kind"] = {"Enum": [{"fields": [self.field]}]}
        self.assertRaisesRegex(ValueError, "conditional", self.paths, self.record)

    def test_cycles(self):
        self.field["ty"] = self.record
        self.assertRaisesRegex(ValueError, "invalid loan layout", self.paths, self.record)

    def test_hidden_borrow(self):
        params = {"Instantiated": {"skip_binder": {"types": [self.borrow, self.word]}}}
        self.item["kind"] = "Opaque"
        self.item["item_meta"] = {"name": [{"Ident": [x, 0]} for x in ("alloc", "vec", "Vec")] +
                                  [params]}
        self.assertRaisesRegex(ValueError, "unsupported opaque loan", self.paths, self.record)

    def test_argument_position(self):
        fn = SimpleNamespace(key="f", arity=1, locals=[{}, {"index": 1, "ty": self.borrow}])
        decl = {"signature": {"inputs": [self.borrow]}}
        self.assertEqual(borrow_paths.signature(self.c, fn, decl), [".arg 0"])
        fn.locals[1]["ty"] = self.word
        self.assertRaisesRegex(ValueError, "parameter slot", borrow_paths.signature,
                               self.c, fn, decl)


class Reader(unittest.TestCase):
    def test_type_identity(self):
        self.assertEqual(ir.ty({"HashConsedValue": [19, {}]}), ir.ty({"Deduplicated": 19}))
        self.assertRaises(ValueError, ir.ty, {"Deduplicated": False})
        self.assertRaises(ValueError, ir.ty, {"Other": 19})
        self.assertRaises(ValueError, ir.ty, {"Deduplicated": 19, "Other": 1})

    def test_widths(self):
        for w, bits in [("U8", 8), ("U32", 32), ("U64", 64), ("U128", 128), ("Usize", 64)]:
            n = str(2**bits - 1)
            self.assertEqual(ir.literal(literal(n, w)), f".uint .{w.lower()} {n}")
            self.assertRaises(ValueError, ir.literal, literal(str(2**bits), w))
        for n in ["-1", "+7", "05", " 1", 1, 1.5, True, "２"]:
            self.assertRaises(ValueError, ir.literal, literal(n))

    def test_copy_layout(self):
        def adt(n):
            return {"Adt": {"id": {"Adt": n}, "generics": {"regions": [], "types": []}}}
        src, dst = {"Deduplicated": 24}, {"Deduplicated": 25}
        types = [{"def_id": i, "kind": "same"} for i in range(2)]
        c = SimpleNamespace(types=types, resolve=lambda t: adt(t["Deduplicated"] - 24))
        self.assertEqual(ir.copy_layout(c, src, dst), (24, 25, 0, 1))
        types[1]["kind"] = "changed"
        self.assertRaisesRegex(ValueError, "different copy layouts", ir.copy_layout, c, src, dst)

    def test_unsize(self):
        src, dst = {"Deduplicated": 24}, {"Deduplicated": 25}
        elem = {"Literal": {"UInt": "U32"}}
        array = {"Array": [elem, literal("5")]}
        view = {"Slice": elem}
        refs = {24: {"Ref": ["a", array, "Shared"]}, 25: {"Ref": ["b", view, "Shared"]},
                26: {"Ref": ["c", view, "Shared"]}}
        c = SimpleNamespace(resolve=lambda t: refs[t["Deduplicated"]] if "Deduplicated" in t else t)
        md = {"Length": literal("5")}
        spec = [src, {"Deduplicated": 26}, md]
        ir.unsize(c, spec, src, dst)
        md["Length"] = literal("6")
        self.assertRaises(ValueError, ir.unsize, c, spec, src, dst)
        md["Length"] = literal("5")
        view["Slice"] = {"Literal": {"UInt": "U8"}}
        self.assertRaises(ValueError, ir.unsize, c, spec, src, dst)
        view["Slice"] = elem
        refs[24]["Ref"][2] = "Mut"
        self.assertRaises(ValueError, ir.unsize, c, spec, src, dst)

    def test_pointer_cast(self):
        src = {"Deduplicated": 24}
        dst = {"Deduplicated": 25}
        types = {24: "core::ptr::non_null::NonNull", 26: "core::mem::maybe_uninit::MaybeUninit"}
        raw = {"RawPtr": [{"Deduplicated": 26}, "Shared"]}
        c = SimpleNamespace(ty_name=lambda t: types[t["Deduplicated"]], resolve=lambda _: raw)
        term = {"UnaryOp": [{"Cast": {"Transmute": [src, dst]}}, {"Copy": slot(4)}]}
        ir.pointer_cast(c, slot(2, 25), term)
        self.assertRaises(ValueError, ir.pointer_cast, c, slot(2, 24), term)
        raw["RawPtr"][1] = "Mut"
        self.assertRaises(ValueError, ir.pointer_cast, c, slot(2, 25), term)
        raw["RawPtr"][1] = "Shared"
        types[24] = "anything_else"
        self.assertRaises(ValueError, ir.pointer_cast, c, slot(2, 25), term)

    def test_assign(self):
        rhs = {"BinaryOp": [{"Add": "Wrap"}, {"Move": slot(3)}, {"Const": literal("7")}]}
        self.assertEqual(ir.step({"kind": {"Assign": [slot(1), rhs]}}),
                         ".assign (.slot 1 24) (.binary .wrapAdd (.move (.slot 3 24)) "
                         "(.lit (.uint .usize 7) 24))")
        self.assertRaises(ValueError, ir.value, {"Use": [{"Copy": slot(1)}, "unknown"]})
        self.assertRaises(ValueError, ir.value, {"UnaryOp": [{"Not": {}}, {"Move": slot(1)}]})

    def test_arithmetic_modes(self):
        for op in [{"Add": "Checked"}, {"Div": "Wrap"}, {"Shr": "Checked"}, "Missing"]:
            self.assertRaises(ValueError, ir.binary, op)
        self.assertEqual(ir.binary({"Rem": "UB"}), ".rem")
        self.assertEqual(ir.binary({"Shl": "Wrap"}), ".wrapShl")
        self.assertEqual(ir.binary({"Shr": "Wrap"}), ".wrapShr")

    def test_round_constant_cast(self):
        src, dst = {"UInt": "U64"}, {"Int": "I64"}
        self.assertEqual(ir.cast({"Cast": {"Scalar": [src, dst]}}), ".u64ToI64")
        for bad in [[dst, src], [src, {"Int": "I32"}], [{"UInt": "U32"}, dst],
                    [{"UInt": "U64", "Int": "I64"}, src], [src, dst, src]]:
            self.assertRaises(ValueError, ir.cast, {"Cast": {"Scalar": bad}})

    def test_comparison_operations(self):
        src, dst = {"Deduplicated": 65}, {"Deduplicated": 66}
        self.assertEqual(ir.value({"UnaryOp": ["Not", {"Move": slot(3)}]}),
                         ".cast (.boolNot) (.move (.slot 3 24))")
        self.assertEqual(ir.cast({"Cast": {"RawPtr": [src, dst]}}), ".rawPtr 65 66")
        self.assertEqual(ir.binary("Offset"), ".offset")
        self.assertEqual(ir.binary("BitXor"), ".bitXor")
        self.assertRaises(ValueError, ir.cast, "Neg")
        self.assertRaises(ValueError, ir.binary, {"Offset": "Wrap"})

    def test_index_projections(self):
        offset = {"offset": {"Copy": slot(4)}, "from_end": False}
        self.assertEqual(ir.place(projection({"Index": offset})),
                         "(.index (.slot 1 24) (.copy 4 24) 25)")
        for edit in [{"from_end": True}, {"offset": {"Move": slot(4)}},
                     {"offset": {"Const": literal("2", "U32")}}]:
            self.assertRaises(ValueError, ir.place, projection({"Index": dict(offset, **edit)}))
        self.assertRaises(ValueError, ir.place, projection({"Subslice": {}}))

    def test_storage(self):
        self.assertEqual(ir.step({"kind": {"StorageLive": 4}}), ".live 4")
        self.assertEqual(ir.step({"kind": {"StorageDead": 4}}), ".dead 4")
        self.assertEqual(ir.step({"kind": {"PlaceMention": slot(1)}}), ".mention (.slot 1 24)")
        self.assertRaises(ValueError, ir.step, {"kind": {"Unknown": 0}})

    def test_panic_payload_is_separate(self):
        check = {"cond": {"Move": slot(2, 10)}, "expected": False,
                 "check_kind": {"DivisionByZero": {"Copy": slot(7)}}}
        term = {"Assert": {"assert": check, "target": 12, "on_unwind": 35}}
        self.assertEqual(ir.end(None, term),
                         ".check (.move (.slot 2 10)) false (.division (.copy (.slot 7 24))) 12 35")
        check["expected"] = 0
        self.assertRaises(ValueError, ir.end, None, term)

    def test_switch_byte(self):
        value = {"Scalar": {"Unsigned": ["U8", "253"]}}
        targets = [{"UInt": "U8"}, [(value, 6)], 1]
        term = {"Switch": {"discr": {"Copy": slot(3)}, "targets": {"SwitchInt": targets}}}
        self.assertEqual(ir.end(None, term), ".switchInt (.copy (.slot 3 24)) [(253,6)] 1")
        for bad in (["U8", "256"], ["U8", "-1"], ["Usize", "253"]):
            value["Scalar"]["Unsigned"] = bad
            self.assertRaises(ValueError, ir.end, None, term)

    def test_switch(self):
        value = {"Scalar": {"Signed": ["Isize", "4"]}}
        targets = [{"Int": "Isize"}, [(value, 6)], 1]
        cond = {"Copy": slot(3)}
        term = {"Switch": {"discr": cond, "targets": {"SwitchInt": targets}}}
        self.assertEqual(ir.end(None, term), ".switchInt (.copy (.slot 3 24)) [(4,6)] 1")
        for n in ["-1", str(2**63)]:
            value["Scalar"]["Signed"][1] = n
            self.assertRaises(ValueError, ir.end, None, term)
        term["Switch"]["targets"] = {"If": [2, 4, 6]}
        self.assertRaises(ValueError, ir.end, None, term)

    def test_empty_depth(self):
        def block(term, *steps):
            return {"statements": [{"kind": op} for op in steps],
                    "terminator": {"kind": term}}
        tail = block("Return")
        drop = block({"Drop": {"target": 3}}, {"StorageDead": 1})
        loop = block({"Goto": {"target": 0}}, {"StorageLive": 1})
        entry = block({"Switch": {"targets": {"If": [1, 2]}}})
        f = SimpleNamespace(key="branch", blocks=[entry, loop, drop, tail])
        self.assertEqual(block_depth.ranks(f, {}), {0: 3, 2: 2, 3: 1})
        self.assertEqual(block_depth.ranks(f, {3: "return hook"}), {0: 2, 2: 1})

    def test_empty_cycle(self):
        block = {"statements": [{"kind": {"PlaceMention": slot(1)}}],
                 "terminator": {"kind": {"Goto": {"target": 0}}}}
        f = SimpleNamespace(key="cycle", blocks=[block])
        self.assertRaisesRegex(ValueError, "empty block cycle", block_depth.ranks, f, {})

    def test_trait_implementation(self):
        ref = {"trait_decl_ref": {"skip_binder": {"id": 8}}}
        inv = {"func": {"Regular": {"kind": {"Trait": [ref, 0]}}}}
        block = {"terminator": {"kind": {"Call": {"call": inv}}}}
        f = SimpleNamespace(key="a", blocks=[block, block])
        g = SimpleNamespace(key="b", blocks=[block])
        crate = SimpleNamespace(resolve=lambda x: x)
        owners = {"a": {"def_id": 17}, "b": {"def_id": 18}}
        targets = {"a": {0: 25, 1: 26}, "b": {0: 27}}
        modules = {"test": [(f,), (g,)]}
        src = ir.implementations(crate, modules, owners, targets)
        self.assertIn("| 17,0,8,0 => some 25", src)
        self.assertIn("| 17,1,8,0 => some 26", src)
        self.assertIn("| 18,0,8,0 => some 27", src)
        owners["b"]["def_id"] = 17
        with self.assertRaisesRegex(ValueError, "duplicate call site"):
            ir.implementations(crate, modules, owners, targets)
        owners["b"]["def_id"] = 18
        targets["a"][1] = None
        with self.assertRaisesRegex(ValueError, "unresolved trait call"):
            ir.implementations(crate, modules, owners, targets)

    def test_hook_labels(self):
        f = SimpleNamespace(key="test")
        site = ("call", 2, "name", None)
        args = {0: ([], 0), -1: ([], 0)}
        self.assertIn(".worker ⟨2,0,0⟩ ⟨2,0,1⟩", ir.labels(f, {0: site, -1: site}, args))
        self.assertRaises(ValueError, ir.labels, f, {-1: site}, args)
        self.assertRaises(ValueError, ir.labels, f, {0: ("call", 1, "mir::new", None)}, args)


if __name__ == "__main__":
    unittest.main()
