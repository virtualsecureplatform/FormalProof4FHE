"""Immutable operand projection for selected MIR call sites.

Follow single writers and identical immutable projections at a join. The type-checked MIR's initialization
rules guarantee such a writer ran on a path that reads the local. A local
whose address can be written through, an ambiguous join, a dynamic indexing operation, or
the result of a repeated call is a hole. Argument numbering starts at 0
in the interface (MIR uses slot 0 for the return value).
"""
from collections import Counter, defaultdict

from .project import Function, assign, local, normal, path, reachable, require, root, variable


def on_loop(f, i):
    seen = set()
    todo = list(normal(f.blocks[i]["terminator"]["kind"]))
    while todo:
        j = todo.pop()
        if i == j:
            return True
        if j not in seen:
            seen.add(j)
            todo.extend(normal(f.blocks[j]["terminator"]["kind"]))
    return False


class Operands:
    comparison_keys = frozenset({"proofOfWork", "fused", "prefixed"})

    def __init__(self, crate, f, selected):
        self.crate = crate
        self.f = f
        self.whir = f.key in {"plainStep", "liftStep", "plainChecks", "liftChecks",
                             "batchFold", "batchFoldPlain"}
        self.gate = f.key in {"pair", "single", "batchPair", "batchSingle"}
        self.binding = f.key in {"directBind", "stackedBind", "stacked"} or self.gate
        self.lookup = f.key in {"algebra", "stackedAlgebra"}
        self.selected = selected
        counts = Counter(x[1] for x in selected.values())
        self.once = {i: l for i, (_, l, _, _) in selected.items()
                     if counts[l] == 1 and not on_loop(f, i)}
        self.writers = defaultdict(list)
        self.mutated = set()
        self.memo = {}
        for i in range(f.arity):
            self.writers[i + 1].append(("in", i))
        for i in reachable(f):
            block = f.blocks[i]
            for statement in block["statements"]:
                assignment = statement["kind"].get("Assign")
                if assignment:
                    dest, rhs = assignment
                    self.write(dest, ("assign", (dest, rhs)))
                    ref = rhs.get("Ref")
                    if ref and ref["kind"] not in {"Shared", "Shallow"}:
                        self.mutated.add(root(ref["place"]))
                    if "RawPtr" in rhs:
                        self.mutated.add(root(rhs["RawPtr"]["place"]))
            term = block["terminator"]["kind"]
            if "Call" in term:
                call = term["Call"]["call"]
                self.write(call["dest"], ("call", (i, call)))

    def write(self, dest, writer):
        if (d := local(dest)) is not None:
            self.writers[d].append(writer)
        else:
            self.mutated.add(root(dest))

    def value(self, slot):
        if slot in self.memo:
            return self.memo[slot]
        writers = self.writers[slot]
        if not writers or slot in self.mutated:
            return None
        self.memo[slot] = None  # also break cycles through a loop
        if len(writers) != 1:
            if self.f.key in {"batchPair", "batchSingle"} and len(writers) == 2:
                # The number of borrow slots has one writer on each outcome
                # of the Goldilocks mode test. Inspect *all* normal paths on
                # either side. If this is another local, leave it unknown.
                coord = ("ret", 4)
                by_arm = []
                for yes in (True, False):
                    seen, todo, assignments = set(), [0], []
                    while todo:
                        n = todo.pop()
                        if n in seen:
                            continue
                        seen.add(n)
                        block = self.f.blocks[n]
                        for action in block["statements"]:
                            if pair := action["kind"].get("Assign"):
                                if local(pair[0]) == slot:
                                    assignments.append(self.rvalue(*pair))
                        term = block["terminator"]["kind"]
                        if "Call" in term:
                            call = term["Call"]["call"]
                            if local(call["dest"]) == slot:
                                assignments.append(self.call(n, call))
                        if self.decision(n) == (coord, 1) and "If" in term["Switch"]["targets"]:
                            todo.append(term["Switch"]["targets"]["If"][0 if yes else 1])
                        else:
                            todo.extend(normal(term))
                    if len(assignments) != 1 or not assignments[0]:
                        return None
                    by_arm.append(assignments[0])
                self.memo[slot] = ("select", coord, *by_arm)
                return self.memo[slot]
            if self.lookup and len(writers) == 2 and all(
                    k == "call" and d[0] in self.once and self.crate.callee(d[1]).endswith("::verify_layers")
                    for k, d in writers):
                # Both arms write the same MIR destination before map_err.
                # Trace normal reachability for each discriminant. Reject
                # an ambiguous writer even if both calls have the same type.
                cases = []
                for present in (True, False):
                    seen, todo = set(), [0]
                    while todo:
                        i = todo.pop()
                        if i in seen:
                            continue
                        seen.add(i)
                        term = self.f.blocks[i]["terminator"]["kind"]
                        if self.decision(i) == (("arg", 6), None):
                            _, arms, other = term["Switch"]["targets"]["SwitchInt"]
                            [(tag, some)] = arms
                            require(tag == {"Scalar": {"Signed": ["Isize", "1"]}}, self.f.key)
                            todo.append(some if present else other)
                        else:
                            todo.extend(normal(term))
                    [value] = [self.call(*d) for _, d in writers if d[0] in seen]
                    require(value and value[0] == "ok", self.f.key, "layer result")
                    cases.append(value[1])
                self.memo[slot] = ("ok", ("select", ("arg", 6), *cases))
            if self.f.key == "dispatch" and all(
                    k == "assign" and "Ref" in d[1] for k, d in writers):
                # The three opening variants borrow row_evals at the
                # very same field path. Keep only unanimous projections.
                terms = {self.rvalue(*d) for _, d in writers}
                if len(terms) == 1:
                    self.memo[slot] = terms.pop()
            return self.memo[slot]
        kind, arg = writers[0]
        if kind == "in":
            v = ("arg", arg)
        elif kind == "call":
            v = self.call(*arg)
        else:
            v = self.rvalue(*arg)
        self.memo[slot] = v
        return v

    def place(self, p):
        k = p["kind"]
        if "Local" in k:
            return self.value(k["Local"])
        if "Global" in k:
            item = self.crate.mod["global_decls"][k["Global"]["id"]]
            name = path(item)
            if name == "pcs::matrix_weighted::whir::impl::RELATION_DOMAIN" and self.f.key != "label":
                # Resolve the shared slice from its MIR constant initializer.
                # Failing to resolve would leave one append label unconstrained.
                fn, args = item["value"]["kind"]["Call"]
                body = self.crate.functions[fn["kind"]["Fun"]["Regular"]]["body"]["Unstructured"]
                require(not args and not body["locals"]["arg_count"], name)
                init = Function("label", name, body["body"], body["locals"]["locals"], "", 0)
                value = Operands(self.crate, init, {}).value(0)
                require(value and value[0] == "bytes", name)
                return value
            return ("named", name)
        if "Projection" not in k:
            return None
        base, proj = k["Projection"]
        v = self.place(base)
        if v is None:
            return None
        if proj == "Deref":
            ty = self.crate.resolve(base["ty"])
            return v if "Ref" in ty and ty["Ref"][2] == "Shared" else None
        if ((self.whir or self.binding or self.f.key in {"accBind", "direct", "rotationStep"}
             or self.f.full_name == "snarks::packed_pbs::canonical::contexts")
                and "Index" in proj and not proj["Index"]["from_end"]):
            offset = self.operand(proj["Index"]["offset"])
            if offset:
                return ("idx", v, offset)
        if "Field" not in proj:
            return None
        meta, field = proj["Field"]
        if "Tuple" in meta and v[0] == "tuple":
            return v[1][field]
        if "Adt" in meta and v[0] == "oracle":
            return v[1][field]
        if "Adt" in meta:
            idx, variant = meta["Adt"]
            if variant is not None:
                # Project just the successful payload of Result/Try.
                ty = path(self.crate.types[idx])
                if ty in {"pcs::matrix_weighted::whir::MultiRootProof",
                          "pcs::matrix_weighted::whir::InnerParams"}:
                    # Guarded by Rust's successful variant match. Fields
                    # of each variant are numbered from zero.
                    return ("field", field, v)
                if v[0] == "liftedRows":
                    require(ty == "core::option::Option" and variant == 1 and field == 0, self.f.key)
                    return ("field", 2, ("field", 0, v[1]))
                if (self.f.key in {"liftGamma", "plainGamma"} and ty == "core::option::Option"
                        and variant == 1 and field == 0):
                    return ("field", field, v)
                if field == 0 and variant == 0 and (
                    (ty == "core::ops::control_flow::ControlFlow" and v[0] == "try") or
                    (ty == "core::result::Result" and v[0] == "ok")
                ):
                    return v[1]
                return None
        elif "Tuple" not in meta:
            return None
        if v[0] in ("ok", "try"):
            return None
        return ("field", field, v)

    def operand(self, op):
        for tag in ("Move", "Copy"):
            if tag in op:
                return self.place(op[tag])
        raw = op.get("Const", {}).get("kind", {})
        lit = raw.get("Literal", {})
        if "Bool" in lit:
            return ("flag", lit["Bool"])
        if "Unsigned" in lit.get("Scalar", {}):
            ty, val = lit["Scalar"]["Unsigned"]
            if (ty == "Usize"
                    or (ty == "U32" and self.f.key == "trustedParent")
                    or (ty == "U64" and self.f.key in {"proofOfWork", "algebra", "stackedAlgebra"})):
                return ("size", int(val))
        # Distinguish the NAND and normalization mappers from other callbacks of
        # the same type. It is a zero-sized Rust function item.
        if "FnDef" in raw:
            fun = raw["FnDef"]["kind"].get("Fun", {})
            if "Regular" in fun:
                name = path(self.crate.functions[fun["Regular"]])
                if name in {
                    "snarks::packed_pbs::canonical::impl::from_nand",
                    "snarks::packed_pbs::canonical::statement",
                    "snarks::packed_pbs::canonical::normalize_general_statement",
                }:
                    return ("named", name)
        if "TraitConst" in raw:
            ref, slot = raw["TraitConst"]
            i = self.crate.resolve(ref)["trait_decl_ref"]["skip_binder"]["id"]
            name = path(self.crate.mod["trait_decls"][i])
            name += "::" + self.crate.mod["assoc_item_names"][i]["consts"][slot]
            if name == "pcs::utils::hash::Hash::SUITE_ID":
                return ("named", name)
        return None

    def rvalue(self, dest, rhs):
        if ("BinaryOp" in rhs and
                (self.crate.resolve(dest["ty"]) == {"Literal": {"UInt": "Usize"}} or
                 self.lookup and self.crate.resolve(dest["ty"]) == {"Literal": {"UInt": "U64"}})):
            kind, x, y = rhs["BinaryOp"]
            if self.f.key == "prefixed" and kind == {"Div": "UB"}:
                return ("quotient", self.operand(x), self.operand(y))
            if kind in ({"Add": "Wrap"}, {"Mul": "Wrap"}) or (
                    (self.whir or self.lookup or self.gate or self.f.key == "dispatch") and kind in ({"Sub": "Wrap"}, {"Shl": "Wrap"})):
                a, b = self.operand(x), self.operand(y)
                if a and b:
                    return (next(iter(kind)).lower(), a, b)
        if "BinaryOp" in rhs and (self.whir or self.lookup or self.gate or self.f.key in self.comparison_keys):
            kind, x, y = rhs["BinaryOp"]
            if kind == "Gt" and "Move" in x and self.operand(y) == ("size", 0):
                ty = self.crate.resolve(x["Move"]["ty"])
                if ty == {"Literal": {"UInt": "Usize"}} and (a := self.operand(x)):
                    return ("unequal", a, ("size", 0))
            if kind == "Lt" and "Move" in x:
                ty = self.crate.resolve(x["Move"]["ty"])
                a, b = self.operand(x), self.operand(y)
                if (ty == {"Literal": {"UInt": "Usize"}} and a and b
                        and b[0] == "size" and b[1] > 0):
                    return ("ge", ("size", b[1] - 1), a)
            if kind in ("Ne", "Ge") and "Move" in x:
                ty = self.crate.resolve(x["Move"]["ty"])
                if ty in ({"Literal": {"UInt": "Usize"}}, {"Literal": {"UInt": "U64"}}):
                    a, b = self.operand(x), self.operand(y)
                    if a and b:
                        return ("unequal" if kind == "Ne" else "ge", a, b)
        if "Use" in rhs:
            return self.operand(rhs["Use"][0])
        if "Ref" in rhs and rhs["Ref"]["kind"] == "Shared":
            return self.place(rhs["Ref"]["place"])
        if "UnaryOp" in rhs:
            op, value = rhs["UnaryOp"]
            if (self.binding or self.f.key in {"prefixed", "prefixMono"}) and op == {"Cast": {"Scalar": [{"UInt": "U32"}, {"UInt": "Usize"}]}}:
                return self.operand(value)
            if (self.f.key == "prefixed" and
                    op == {"Cast": {"Scalar": [{"UInt": "Usize"}, {"UInt": "U32"}]}}):
                return ("u32", self.operand(value))
            if ((self.whir or self.gate or self.f.key in {"fused", "prefixed", "keyBatch"}) and
                    op == {"Cast": {"Scalar": [{"UInt": "Usize"}, {"UInt": "U64"}]}}):
                return self.operand(value)
            if isinstance(op, dict) and "Unsize" in op.get("Cast", {}):
                # A shared array reference coerced to a slice.
                source, dest, _ = op["Cast"]["Unsize"]
                ts, td = self.crate.resolve(source), self.crate.resolve(dest)
                if "Ref" in ts and "Ref" in td and ts["Ref"][2] == td["Ref"][2] == "Shared":
                    bs = self.crate.resolve(ts["Ref"][1])
                    bd = self.crate.resolve(td["Ref"][1])
                    if "Array" in bs and "Slice" in bd:
                        size = bs["Array"][1]["kind"].get("Literal", {})
                        if (self.whir or self.gate) and size.get("Scalar", {}).get("Unsigned") == ["Usize", "0"]:
                            return ("empty",)
                        return self.operand(value)
        if "Aggregate" in rhs:
            kind, args = rhs["Aggregate"]
            if "Adt" in kind:
                adt = kind["Adt"][0]["id"]
                if (self.f.key in {"liftEntry", "direct", "fused"}
                        and "Adt" in adt and len(args) == 1
                        and path(self.crate.types[adt["Adt"]]) == "core::option::Option"
                        and kind["Adt"][1] == 1):
                    v = self.operand(args[0])
                    return ("someValue", v) if v else None
                if (self.f.key in {"plain", "lift", "plainEntry", "lookup", "stacked",
                                   "algebra", "stackedAlgebra", "prefixed", "key", "keyBatch"}
                        and "Adt" in adt and not args
                        and path(self.crate.types[adt["Adt"]]) == "core::option::Option"
                        and kind["Adt"][1] == 0):
                    return ("absent",)
                if (self.f.key in {"batchFold", "batchFoldPlain"} and "Adt" in adt and
                        path(self.crate.types[adt["Adt"]]).split("#")[0] in {
                          "pcs::matrix_weighted::whir::batchfold::verify::closure",
                          "pcs::matrix_weighted::whir::batchfold::verify_plain::closure"}):
                    return ("tuple", tuple(self.operand(op) for op in args))
                if (self.f.key == "dispatch" and "Adt" in adt and
                        path(self.crate.types[adt["Adt"]]) ==
                        "pcs::matrix_weighted::whir::impl::verify_deferred_multi_root_inner::closure"):
                    return ("tuple", tuple(self.operand(op) for op in args))
                if (self.f.key == "tablePaths" and "Adt" in adt and
                        path(self.crate.types[adt["Adt"]]) in {
                            "core::ops::range::Range", "pcs::whir::verify_table_paths::closure"}):
                    return ("tuple", tuple(self.operand(op) for op in args))
                if (self.f.key == "stacked" and "Adt" in adt and
                        path(self.crate.types[adt["Adt"]]) ==
                        "snarks::packed_extension_lookup::canonical::mult_gkr::StackedVirtualPcs"):
                    require(len(args) == 3, self.f.key)
                    base, variables, width = map(self.operand, args)
                    return ("prepend", base, ("pair", variables, width))
                if (self.f.key in {"direct", "rotationStep"} and "Adt" in adt and
                        path(self.crate.types[adt["Adt"]]) == "snarks::packed_oracle::CanonicalVerifierOracle"):
                    return ("oracle", tuple(self.operand(op) for op in args))
                if adt == "Tuple" or (self.whir and "Adt" in adt and
                                     path(self.crate.types[adt["Adt"]]) == "pcs::whir::RoundTables"):
                    return ("tuple", tuple(self.operand(op) for op in args))
            if "Array" in kind:
                if self.f.full_name.endswith(("::contexts", "::bind_virtual_input_ntt")) or self.f.key == "keyBatch":
                    if len(args) in (6, 17):
                        return ("tuple", tuple(self.operand(x) for x in args))
                if self.f.key in {"direct", "rotationStep"} and len(args) == 2:
                    first = self.operand(args[0])
                    if first and first[0] == "oracle":
                        return ("pair", first, self.operand(args[1]))
                if self.f.key == "direct" and len(args) == 2:
                    return ("pair", self.operand(args[0]), self.operand(args[1]))
                bs = [x.get("Const", {}).get("kind", {}).get("Literal", {}).get("Scalar", {})
                      .get("Unsigned", []) for x in args]
                if bs and all(b and b[0] == "U8" for b in bs):
                    return ("bytes", tuple(int(b[1]) for b in bs))
        return None

    def projection(self, c, name):
        """Resolve a shared PCS accessor and an optional trait forwarding shim."""
        n = c["func"]["Regular"]["kind"]["Fun"]["Regular"]
        item = self.crate.functions[n]
        body = item["body"]["Unstructured"]
        fun = Function("fieldAccess", name, body["body"], body["locals"]["locals"],
                       None, len(item["signature"]["inputs"]))
        require(fun.arity == 1, name)
        arg = self.operand(c["args"][0])
        rd = Operands(self.crate, fun, {})
        if self.f.key != "fieldAccess":
            rd.binding = True
        v = rd.value(0)
        require(v and v[0] == "field" and v[2] == ("arg", 0), name, v)
        return ("field", v[1], arg) if arg else None

    def call(self, i, c):
        name = self.crate.callee(c)
        args = c["args"]
        if i in self.once:
            v = ("ret", self.once[i])
            return ("ok", v) if self.crate.ty_name(c["dest"]["ty"]) == "core::result::Result" else v
        if self.f.key in {"plainContext", "liftContext", "matrixDigest"}:
            if name == "core::array::impl::as_slice":
                return self.operand(args[0])
            if name == "alloc::string::impl::to_string":
                require(self.operand(args[0]) == ("named", "algebra::goldilocks::impl::MODULUS_VALUE"),
                        self.f.key, "parameter field")
                return ("bytes", tuple(str(2**64 - 2**32 + 1).encode("ascii")))
        if name == "pcs::matrix_weighted::whir::impl::lift_logical_rows":
            tag = self.lift_tag(c["dest"])
            return ("liftedRows", tag) if tag else None
        if name == "snarks::virtual_schedule::accumulator_slices":
            # The reference vector has the same immutable field view as
            # the source vector of vectors. The adapter pins this map.
            return self.operand(args[0])
        if self.f.key == "tablePaths" and name == "rayon::range::impl::into_par_iter":
            # Model a parallel range by the original half-open endpoints.
            return self.operand(args[0])
        if self.f.key == "beep" and name == "alloc::vec::impl::new" and not args:
            return ("empty",)
        if name in {"core::result::impl::map_err", "core::result::impl::inspect"}:
            return self.operand(args[0])
        if name == "core::result::impl::branch":
            v = self.operand(args[0])
            return ("try", v[1]) if v and v[0] == "ok" else None
        if self.f.key in {"prefixed", "prefixMono"} and name == "core::num::impl::ilog2":
            return ("logTwo", self.operand(args[0]))
        if self.gate or self.f.key in {"stacked", "prefixMono"}:
            if name == "core::num::impl::next_power_of_two":
                # ilog2(next_power_of_two(n)) is the stack exponent.
                # next_power_of_two alone wraps to zero on overflow.
                return ("rounded", self.operand(args[0]))
            if name == "core::num::impl::checked_ilog2":
                return ("checkedLog", self.operand(args[0]))
            if name == "core::option::impl::ok_or_else":
                v = self.operand(args[0])
                if v and v[0] == "checkedLog":
                    return ("ok", ("logTwo", v[1]))
        if self.binding or self.f.key in {"fused", "prefixed", "keyBatch", "direct", "key",
                                          "monomial", "prefixMono", "knownPoint", "accBind"}:
            if name.endswith(("::width", "::num_vars")):
                return self.projection(c, name)
        if self.binding:
            if name == "core::num::impl::ilog2":
                return ("logTwo", self.operand(args[0]))
            if name == "core::num::impl::checked_add":
                return ("checkedAdd", self.operand(args[0]), self.operand(args[1]))
            if name == "core::option::impl::ok_or_else":
                v = self.operand(args[0])
                if v and v[0] == "checkedAdd":
                    return ("ok", ("add", *v[1:]))
        if name == "pcs::whir::impl::num_rounds":
            # Derive this pure projection from the actual monomorphized body.
            n = c["func"]["Regular"]["kind"]["Fun"]["Regular"]
            item = self.crate.functions[n]
            body = item["body"]["Unstructured"]
            fun = Function("roundCount", name, body["body"], body["locals"]["locals"],
                           None, len(item["signature"]["inputs"]))
            calls = [self.crate.callee(term["Call"]["call"])
                     for j in reachable(fun) if "Call" in
                     (term := fun.blocks[j]["terminator"]["kind"])]
            require(fun.arity == 1 and calls == ["alloc::vec::impl::len"], name, calls)
            result = Operands(self.crate, fun, {}).value(0)
            require(result == ("length", ("field", 2, ("arg", 0))), name, result)
            v = self.operand(args[0])
            return ("length", ("field", 2, v)) if v else None
        if (self.whir or self.lookup or self.gate) and name == "core::num::impl::saturating_sub":
            if self.crate.resolve(c["dest"]["ty"]) == {"Literal": {"UInt": "Usize"}}:
                a, b = map(self.operand, args)
                if a and b:
                    return ("saturated", a, b)
        if self.whir and name in ("pcs::whir::impl::domain_generator",
                                  "pcs::whir::impl::round_vars"):
            config, index = map(self.operand, args)
            if config and index:
                op = "generator" if name.endswith("::domain_generator") else "remaining"
                return (op, config, index)
        if self.whir and name == "pcs::whir::impl::domain_bits":
            config, index = map(self.operand, args)
            if config and index:
                return ("width", config, index)
        if self.f.key == "dispatch" and name == "alloc::borrow::impl::deref":
            # Cow<[LiftRowLayout]> is represented by its dereferenced slice.
            v = self.operand(args[0])
            require(v == ("ret", 6), "unreviewed Cow projection", v)
            return v
        if self.f.key == "fused" and name == "core::option::impl::is_some":
            v = self.operand(c["args"][0])
            return ("present", v[1]) if v and v[0] == "liftedRows" else None
        if self.f.key == "prefixed" and name == "core::option::impl::is_some":
            v = self.operand(args[0])
            # InnerParams::Lift and Option::Some both have tag 1. Use
            # this fact only as the boolean discriminant in decision().
            return ("liftFlag", v[1]) if v and v[0] == "liftedRows" else None
        if self.f.key == "dispatch" and name == "core::option::impl::is_some":
            v = self.operand(args[0])
            return ("present", v) if v else None
        if name == "alloc::vec::impl::deref" or ((self.whir or self.lookup) and name == "alloc::vec::impl::as_slice"):
            # Vectors, arrays, slices and shared references are interpreted
            # extensionally as ordered sequences in the operand interface.
            return self.operand(args[0])
        if name == "alloc::vec::impl::index" and len(args) == 2:
            # A successful Vec<T>[usize] indexing call returns precisely
            # the projected field. Slice/range indexing remains a hole.
            v, index = map(self.operand, args)
            if (v and self.f.key in {"extractStep", "rotationStep"} and
                    index == ("field", 0, ("arg", 1))):
                return ("idx", v, index)
            if v and index and index[0] == "size":
                return ("field", index[1], v)
        if self.whir and name in {"alloc::vec::impl::index", "core::slice::impl::index"}:
            if len(args) == 2 and any(k in args[1] for k in ("Copy", "Move")):
                arg = args[1].get("Copy", args[1].get("Move"))
                if self.crate.resolve(arg["ty"]) == {"Literal": {"UInt": "Usize"}}:
                    v, i = map(self.operand, args)
                    if v and i:
                        return ("idx", v, i)
        if name in {"alloc::vec::impl::len", "core::slice::impl::len"}:
            v = self.operand(args[0])
            return ("length", v) if v else None
        return None

    def payload(self, disabled):
        """Track direct Result constructors and checked Result forwarding.
        An Err or Result::from_residual can never produce a successful value.
        For the BEEP wrapper restrict only the explicit zero-sample branch.
        """
        require(0 not in self.mutated, self.f.key, "aliased output slot")
        seen, todo, values = set(), [0], set()
        while todo:
            i = todo.pop()
            if i in seen:
                continue
            seen.add(i)
            block = self.f.blocks[i]
            term = block["terminator"]["kind"]
            next_blocks = normal(term)
            if disabled and self.decision(i) == (("arg", 6), 0):
                require("If" in term["Switch"]["targets"], self.f.key, i)
                next_blocks = next_blocks[:1]
            todo.extend(next_blocks)
            if "Call" in term:
                call = term["Call"]["call"]
                if local(call["dest"]) == 0:
                    if (self.f.key == "knownStep" and self.once.get(i) == 1 and
                            self.crate.callee(call) ==
                            "snarks::packed_key_switch::canonical::protocol::virtual_public_input_query"):
                        values.add(("ret", 1))
                        continue
                    if (self.f.key in {"directPreflight", "stackedPreflight"}
                            and self.once.get(i) == 2 and self.crate.callee(call).endswith("::issue_requests")):
                        values.add(("ret", 2))
                        continue
                    if ((self.f.key in {"knownPoint", "accBind", "hadamard"} or
                         self.f.full_name == "snarks::packed_pbs::canonical::contexts") and
                            self.crate.callee(call) == "core::result::impl::map_err"):
                        # map_err preserves the payload of every successful call.
                        v = self.operand(call["args"][0])
                        require(v and v[0] == "ok" and self.exposed(v[1]),
                                self.f.key, i, "missing challenge projection")
                        values.add(v[1])
                        continue
                    require(self.crate.callee(call) == "core::result::impl::from_residual",
                            self.f.key, i, "unexpected result write")
            for st in block["statements"]:
                assignment = st["kind"].get("Assign")
                if not assignment or local(assignment[0]) != 0:
                    continue
                status = assign(self.crate, *assignment)
                require(status[:2] == ("set", 0), self.f.key, i, status)
                if not status[2]:
                    continue
                op, = assignment[1]["Aggregate"][1]
                value = self.message(self.operand(op))
                require(self.exposed(value), self.f.key, i, value)
                values.add(value)
        require(len(values) == 1, self.f.key, "ambiguous return", values)
        return values.pop()

    def message(self, v):
        if v and v[0] == "tuple" and len(v[1]) == 1:
            return ("prepend", self.message(v[1][0]), ("empty",))
        if not v or v[0] != "tuple" or len(v[1]) < 2:
            return v
        *rest, x, y = v[1]
        result = ("pair", self.message(x), self.message(y))
        for field in reversed(rest):
            result = ("prepend", self.message(field), result)
        return result

    def site(self, i):
        term = self.f.blocks[i]["terminator"]["kind"]
        _, label, name, _ = self.selected[i]
        if name == "mir::return":
            if self.f.full_name in {
                    "snarks::packed_pbs::canonical::contexts",
                    "snarks::packed_extension_lookup::canonical::mult_gkr::impl::context",
                    "snarks::packed_bootstrap_key::canonical::public_oracles",
                    "snarks::packed_key_switch::canonical::public_oracles"
            } or self.whir or self.binding or self.lookup or self.gate or self.f.key in {
                    "lookup", "stacked", "beep", "directPreflight", "stackedPreflight",
                    "knownPoint", "accBind", "relation", "hadamard", "accumulator", "monomial", "prefixMono",
                    "knownStep", "extractStep", "rotationStep", "matrixContext",
                    "liftChecksOutsideFold", "plainChecksOutsideFold",
                    "liftStepOutsideFold", "plainStepOutsideFold",
                    "helper70", "helper88", "helper102", "helper110"}:
                disabled = self.f.key == "beep"
                value = self.payload(disabled)
                return [("zeroResult" if disabled else "result", value)], None
            if self.f.key in {"plainCube", "liftCube", "hiddenCube"} or self.f.full_name in {
                    "snarks::packed_pbs::canonical_setup::br_oracles",
                    "snarks::packed_pbs::canonical_setup::ks_oracles"}:
                # The cube closures return final_cube directly. br_oracles
                # and ks_oracles map only the error of public_oracles.
                value = self.value(0)
                require(value == ("ok", ("ret", 1)), self.f.key, "expected forwarded Result")
                return [("result", value[1])], None
            if self.f.key in {"extensionCoin", "liftGamma", "plainGamma",
                              "plainContext", "liftContext", "matrixDigest", "plainDigest", "liftDigest"}:
                value = self.value(0)
                require(self.exposed(value), self.f.key, "missing return projection")
                return [("result", value)], None
            return [], None
        if name in ("mir::empty_trailer", "mir::version", "mir::dimension"):
            assignments = [s["kind"]["Assign"] for s in self.f.blocks[i]["statements"]
                           if "Assign" in s["kind"]]
            _, x, y = assignments[-1][1]["BinaryOp"]
            args = [self.operand(x), self.operand(y)]
        else:
            require("Call" in term, i)
            args = [self.operand(x) for x in term["Call"]["call"]["args"]]
        if self.f.key in {"plainContext", "liftContext"} and label == 1:
            [t] = args
            require(t[0] == "tuple" and len(t[1]) == 4, self.f.key)
            tag, modulus, degree, par = t[1]
            require(degree == ("named", "algebra::extension::binomial_extension::impl::D#1"),
                    self.f.key, degree)
            # The concrete dispatch check pins the extension to degree six.
            args = [self.message(("tuple", (tag, modulus, ("size", 6), par)))]
            require(self.exposed(args[0]), self.f.key, args)
        if (name == "snarks::packed_oracle::parameter_contexts"
                or (self.whir and name.endswith(("::append_message", "::visit_whir_rounds", "::call_once")))
                or (self.f.key in {"batchFold", "batchFoldPlain"} and label == 9)
                or (name.endswith("::append_message") and
                    (self.gate or self.f.key in {"direct", "fused", "prefixed", "keyBatch",
                                                "accumulator", "monomial", "prefixMono"} or
                     self.f.full_name.endswith("::bind_virtual_input_ntt")))
                or (self.f.key in {"keyBatch", "fused"} and name == "snarks::virtual_queries::visit_gates")
                or (self.f.key == "dispatch" and label == 3)
                or (self.f.key in {"beginDeferred", "directBind", "stackedBind", "virtualBind"}
                    and name.endswith("::append_message"))
                or (self.f.key == "tablePaths" and name.endswith("::try_for_each"))):
            args = [self.message(v) for v in args]
        if name == "snarks::packed_accumulator::verify_virtual_cmux_deferred":
            arr = args[4]
            if arr and arr[0] == "pair" and arr[1] and arr[1][0] == "oracle":
                par = arr[1][1][0]
                if self.exposed(par):
                    args[4] = ("firstOracle", par)
        # The generator has a modular postcondition. It can only be
        # observed at a full argument slot, never inside a guard.
        def visible(v):
            if v and v[0] == "generator":
                return self.exposed(v[1]) and self.exposed(v[2])
            return self.exposed(v)
        return [v if visible(v) else None for v in args], self.once.get(i)

    def exposed(self, v):
        if v and v[0] in {"present", "someValue", "logTwo", "rounded", "firstOracle", "u32"}:
            return self.exposed(v[1])
        if not v or v[0] in ("try", "ok", "tuple", "oracle", "generator", "liftedRows", "liftFlag", "checkedAdd", "checkedLog"):
            return False
        if v[0] == "field":
            return self.exposed(v[2])
        if v[0] == "length":
            return self.exposed(v[1])
        if v[0] == "select":
            return all(self.exposed(t) for t in v[1:])
        if v[0] in ("add", "mul", "quotient", "sub", "shl", "idx", "width", "remaining", "pair", "prepend", "saturated", "unequal", "ge"):
            return self.exposed(v[1]) and self.exposed(v[2])
        return True

    def lift_tag(self, operand):
        """The Option returned by lift_logical_rows has the InnerParams tag."""
        if self.f.key not in {"direct", "fused", "prefixed"}:
            return None
        d = local(operand)
        if d is None or d in self.mutated or len(self.writers[d]) != 1:
            return None
        kind, data = self.writers[d][0]
        if kind != "call":
            return None
        _, call = data
        name = self.crate.callee(call)
        if name != "pcs::matrix_weighted::whir::impl::lift_logical_rows":
            return None
        n = call["func"]["Regular"]["kind"]["Fun"]["Regular"]
        item = self.crate.functions[n]
        body = item["body"]["Unstructured"]
        f = Function("liftTag", name, body["body"], body["locals"]["locals"],
                     None, len(item["signature"]["inputs"]))
        ops = Operands(self.crate, f, {})
        require(f.arity == 1 and len(f.blocks) == 4 and
                ops.decision(0) == (("field", 7, ("arg", 0)), None), name)
        _, arms, default = f.blocks[0]["terminator"]["kind"]["Switch"]["targets"]["SwitchInt"]
        require(default == 3 and "Abort" in f.blocks[default]["terminator"]["kind"]
                and sorted((int(x["Scalar"]["Signed"][1]), j) for x, j in arms) == [(0, 1), (1, 2)], name)
        require(0 not in ops.mutated and len(ops.writers[0]) == 2, name)
        for tag, branch in enumerate(f.blocks[1:3]):
            writes = [a[1] for s in branch["statements"]
                      if (a := s["kind"].get("Assign")) and local(a[0]) == 0]
            require(len(writes) == 1 and branch["terminator"]["kind"] == "Return", name)
            ty, variant, _ = writes[0]["Aggregate"][0]["Adt"]
            require(variant == tag and path(self.crate.types[ty["id"]["Adt"]]) ==
                    "core::option::Option", name)
            if tag == 1:
                payload = writes[0]["Aggregate"][1]
                require(len(payload) == 1 and ops.operand(payload[0]) ==
                        ("field", 2, ("field", 0, ("field", 7, ("arg", 0)))), name)
        v = self.operand(call["args"][0])
        return ("field", 7, v) if v else None

    def decision(self, i):
        """Discriminant, bool or Option test whose source is immutable."""
        term = self.f.blocks[i]["terminator"]["kind"]
        if "Switch" not in term:
            return None
        switch = term["Switch"]
        d = variable(switch["discr"])
        if d is None or d in self.mutated or len(self.writers[d]) != 1:
            return None
        kind, data = self.writers[d][0]
        targets = switch["targets"]
        if "SwitchInt" in targets and kind == "assign":
            rhs = data[1]
            if "Discriminant" in rhs:
                return self.lift_tag(rhs["Discriminant"]) or self.place(rhs["Discriminant"]), None
        if "If" in targets:
            if kind == "call":
                call = data[1]
                name = self.crate.callee(call)
                if name in {"core::slice::impl::is_empty", "alloc::vec::impl::is_empty"}:
                    v = self.operand(call["args"][0])
                    return (("length", v), 0) if v else None
                if name in ("core::option::impl::is_some", "core::option::impl::is_none"):
                    return self.operand(call["args"][0]), int(name.endswith("some"))
            if kind == "assign" and "BinaryOp" in data[1]:
                op, x, y = data[1]["BinaryOp"]
                if op == "Eq" and (v := self.operand(y)) and v[0] == "size":
                    return self.operand(x), v[1]
            v = self.value(d)
            if v and v[0] == 'liftFlag':
                return v[1], 1
            return v, 1
        return None

    def guards(self, sinks):
        guards = []
        for i in sorted(sinks):
            if not (decision := self.decision(i)):
                continue
            v, yes = decision
            if not self.exposed(v):
                continue
            targets = self.f.blocks[i]["terminator"]["kind"]["Switch"]["targets"]
            if yes is not None:
                arms = [(True, [yes]), (False, [yes])]
            else:
                _, cases, _ = targets["SwitchInt"]
                values = [int(next(iter(x["Scalar"].values()))[1]) for x, _ in cases]
                if any(t < 0 for t in values):
                    continue
                arms = [(True, [j]) for j in values] + [(False, values)]
            # Repeated successors could be reached under multiple tags.
            # Discard those constraints instead of conjoining them.
            ends = sinks[i]
            require(len(ends) == len(arms), i, ends)
            for (src, dst), (pos, tags) in zip(ends, arms):
                if ends.count((src, dst)) == 1:
                    guards.append((src, dst, v, pos, tags))
        return guards
