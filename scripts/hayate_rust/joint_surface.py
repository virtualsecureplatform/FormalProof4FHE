"""Monomorphized projected PBS callers down to the projected PCS verifier."""
from collections import defaultdict

from . import borrow_paths, dataflow, dispatch, foreign, generate, joint_ranks, literals, mir, static_data, ullbc
from .arguments import Operands
from .concrete import GOLD, EXT, SHAKE, STACKED, source, instance, regular, visitor
from .effects import ALT_DIGEST, HASH_OPS, extend, hash_instance, monitor
from .plans import PLANS, ROOTS, stages
from .project import Function, graph, local, path, pick, reachable, require, variable

EXAMPLE = "hayate_projected_verifiers"
PROJECTION = "pcs::matrix_weighted::whir::batchfold::projected::"
IMPL = PROJECTION + "impl::"
ENTRY = IMPL + "verify_deferred"

GLOBALS = {
    4: static_data.MODULUS,
    5: literals.BASIS,
    7: literals.V16,
    17: literals.SUITE,
    41: literals.V17,
    96: IMPL + "ACCUMULATOR_DOMAIN",
    160: IMPL + "RELATION_DOMAIN",
    279: "core::num::impl::MAX",
}


FORWARD = {"plainEntry": 140, "liftEntry": 148}
HELPERS = {
    77: ("width", IMPL + "width"),
    109: ("numVars", IMPL + "num_vars"),
    129: ("liftRows", IMPL + "lift_logical_rows"),
    134: ("witnessGroup", IMPL + "deferred_witness_group"),
    140: ("plain", ENTRY + "_multi_root"),
    148: ("lift", ENTRY + "_multi_root_with_layouts"),
    287: ("storedContext", IMPL + "context"),
    420: ("liftParameters", "pcs::matrix_weighted::whir::impl::lift_parameters"),
    434: ("witness", "pcs::matrix_weighted::whir::witness_group"),
    863: ("numRows", IMPL + "lift_logical_rows::impl::call_once"),
}


def check(c):
    require(c.mod["crate_name"] == EXAMPLE and c.mod["options"]["monomorphize"], EXAMPLE)
    for i, (_, name) in HELPERS.items():
        require(path(c.functions[i]) == name and c.functions[i]["def_id"] == i, "helper", name)
        require([f["def_id"] for f in c.functions if f and path(f) == name] == [i],
                "overloaded helper", name)
    for d in c.functions:
        if d and path(d).split("::")[-1] in {v for _, v in ROOTS.values()}:
            ts = instance(d)["types"]
            require(list(map(c.ty_name, ts)) == [GOLD, EXT, SHAKE, PROJECTION + "Parameters"], path(d))
            typ = c.types[c.resolve(ts[1])["Adt"]["id"]["Adt"]]
            extension = instance(typ)
            require(list(map(c.resolve, extension["types"])) == [c.resolve(ts[0])]
                    and len(extension["const_generics"]) == 1
                    and extension["const_generics"][0]["kind"] ==
                    {"Literal": {"Scalar": {"Unsigned": ["Usize", "6"]}}}, path(d), "extension")


def inventory(c, rust):
    groups = {name: PLANS[name] for name in ("snarks", "lookup", "zero", "surface")}
    groups["forwards"] = {
        "plainEntry": (ENTRY.removeprefix("pcs::") + "_multi_root", stages("verify_deferred")),
        "liftEntry": (ENTRY.removeprefix("pcs::") + "_multi_root_with_layouts", stages("verify_deferred")),
    }
    specs = {key: suffix for group in groups.values() for key, (suffix, _) in group.items()}
    bodies, keys = {}, {}
    for d in c.functions:
        if not d or "Unstructured" not in d["body"]:
            continue
        name = path(d)
        for raw, suffix in specs.items():
            if not name.endswith("::" + suffix) or raw == "stackedAlgebra":
                continue
            if raw.startswith("call") and name != EXAMPLE + "::" + suffix:
                continue
            key = raw
            if raw == "algebra":
                param = c.ty_name(instance(d)["types"][3])
                require(param in {STACKED, PROJECTION + "Parameters"}, param)
                if param == STACKED:
                    key = "stackedAlgebra"
            body = d["body"]["Unstructured"]
            require(key not in bodies and d["def_id"] not in keys, key, name, "duplicate")
            require(c.ty_name(d["signature"]["output"]) == "core::result::Result", key)
            symbol = name if key == raw else name + "<" + key + ">"
            bodies[key] = Function(key, symbol, body["body"], body["locals"]["locals"],
                                   source(c, d, rust), len(d["signature"]["inputs"]))
            keys[d["def_id"]] = key
    require(set(bodies) == set(specs), "missing concrete bodies", sorted(set(specs) - set(bodies)))
    start = [i for i, key in keys.items() if key.startswith("call")]
    extra, trace = extend(c, rust, bodies, keys, start, source, visitor, boundary=ENTRY)
    for i in range(0, len(extra), 16):
        groups["helpers" + str(i // 16)] = dict(list(extra.items())[i:i+16])
    return groups, bodies, keys, trace


class ProjectedOperands(Operands):
    """The projected parameters store the matrix dimensions in geometry."""

    comparison_keys = Operands.comparison_keys | {"keyBatch", "direct", "key"}

    def site(self, i):
        args, bind = super().site(i)
        if self.f.key in FORWARD and self.selected[i][2] == ENTRY:
            # The sole call immediately reborrows the second input. This
            # is the parent at entry, before any mutation of its state.
            require(i == 0 and args[1] is None, self.f.key, i)
            call = self.f.blocks[i]["terminator"]["kind"]["Call"]["call"]
            slot = variable(call["args"][1])
            require(slot is not None and slot not in self.mutated and self.mutated == {2}
                    and self.writers[2] == [("in", 1)], "transcript alias")
            [(kind, (_, rhs))] = self.writers[slot]
            ref = rhs["Ref"]
            root, proj = ref["place"]["kind"]["Projection"]
            require(kind == "assign" and ref["kind"] == "TwoPhaseMut"
                    and local(root) == 2 and proj == "Deref", "transcript reborrow")
            args[1] = ("arg", 1)
        return args, bind

    def projection(self, call, name):
        if name not in {IMPL + "width", IMPL + "num_vars"}:
            return super().projection(call, name)
        i = call["func"]["Regular"]["kind"]["Fun"]["Regular"]
        d = self.crate.functions[i]
        b = d["body"]["Unstructured"]
        f = Function("fieldAccess", name, b["body"], b["locals"]["locals"],
                     None, len(d["signature"]["inputs"]))
        col = int(name.endswith("::width"))
        view = Operands(self.crate, f, {}).value(0)
        require(f.arity == 1 and view == ("field", col, ("field", 0, ("arg", 0))), name, view)
        arg = self.operand(call["args"][0])
        return ("field", col, ("field", 0, arg)) if arg else None

    def lift_tag(self, operand):
        if self.f.key not in {"direct", "fused", "prefixed"}:
            return None
        slot = local(operand)
        if slot is None or slot in self.mutated or len(self.writers[slot]) != 1:
            return None
        kind, data = self.writers[slot][0]
        if kind != "call" or self.crate.callee(data[1]) != IMPL + "lift_logical_rows":
            return None
        arg = self.operand(data[1]["args"][0])
        return ("field", 7, ("field", 0, arg)) if arg else None

    def call(self, i, call):
        if self.crate.callee(call) == IMPL + "lift_logical_rows":
            tag = self.lift_tag(call["dest"])
            return ("liftedRows", tag) if tag else None
        return super().call(i, call)


def sections(c, groups, bodies, keys, trace, entry, rust):
    index = {bodies[k].full_name: (i, bodies[k].arity)
             for i, k in enumerate(k for group in groups.values() for k in group)}
    require(len(index) == len(bodies), "duplicate name")
    instances = {key: c.functions[i] for i, key in keys.items()}
    targets = defaultdict(set)
    outputs, forwarded = {}, set()
    modules = mir.Modules()
    modules.ullbc_layout = ullbc.layout(c)
    modules.ullbc = {}
    for group, entries in groups.items():
        items, modules[group] = [], []
        for key, (_, spec) in entries.items():
            f = bodies[key]
            plan, selected, names = pick(f, c, spec)
            events = trace.get(key, {})
            explicit = set(names.values())
            monitor(f, events, plan, selected, names)
            if key in {"algebra", "stackedAlgebra"}:
                # Virtual-linear binding and used_slots belong to preflight.
                # Certify that neither can interrupt the GKR child. Keep the
                # explicit ZK and validation loops, including both layer arms.
                for loop, _ in plan[3:]:
                    loop[:] = [letter for letter in loop if letter in explicit]
            # The two opening boundaries must be adjacent to the handoff and
            # return, respectively. Ask the control certificate to prove this
            # over the full graph, including every extra monitored helper.
            if key in {"direct", "fused", "prefixed", "key", "keyBatch"}:
                require(plan[-1][1] == [names["+return"]], key, "missing role return")
                plan[-1][0].clear()
                if key in {"direct", "fused", "prefixed"}:
                    plan[-2][0].clear()
            for i, (j, target) in events.items():
                if i in selected and c.ty_name(c.functions[j]["signature"]["output"]) == "core::result::Result":
                    _, label, name, line = selected[i]
                    selected[i] = "call", label, name, line
            sinks, hints = {}, {}
            checked = c.ty_name(instances[key]["signature"]["output"]) == "core::result::Result"
            edges = graph(c, f, selected, sinks, check_result=checked, hints=hints)
            operands = ProjectedOperands(c, f, selected)
            args = {i: operands.site(i) for i in selected}
            guards = operands.guards(sinks)
            for i, (action, letter, name, line) in list(selected.items()):
                if name.startswith("mir::"):
                    continue
                callee = regular(f.blocks[i])
                if i in events:
                    callee = events[i][0]
                    require(events[i][1] == name, key, i, events[i][1], name)
                if name == ENTRY:
                    require(callee == entry and key in FORWARD and instances[key]["def_id"] == FORWARD[key]
                            and regular(f.blocks[i]) == entry, key, i, "wrong entry")
                    forwarded.add(key)
                if callee in keys:
                    other = keys[callee]
                    require(path(c.functions[callee]) == name or
                            (name.startswith("core::ops::function::") and i in events), key, i, callee)
                    selected[i] = action, letter, bodies[other].full_name, line
                    targets[key].add(other)
                elif name in HASH_OPS or name == ALT_DIGEST:
                    selected[i] = action, letter, hash_instance(c, instances[key], callee, name), line
                else:
                    require(name not in index, key, i, name, "unresolved concrete callee")
            item = f, edges, plan, selected, names, args, guards
            modules[group].append(item)
            modules.ullbc[key] = ullbc.body(c, f, instances[key])
            modules.blocks[key] = mir.rows(c, f, selected, args, sinks, hints, checked)
            items.append(generate.section(*item, index, projected=True))
        outputs[group] = generate.module_text(items).replace(
            "HayateRustSource", "HayateSwitch.Joint.Caller").replace(
            "scripts/check-hayate-source.py", "scripts/check-hayate-joint-surface.py").replace(
            "SHAKE, WHIR instances", "SHAKE, projected PBS instances")
    require(forwarded == set(FORWARD), "missing projected call", forwarded)
    todo = []
    for name, (target, _) in ROOTS.items():
        key = "call" + name.capitalize()
        require(targets[key] == {target}, key, targets[key])
        todo.append(key)
    seen = set()
    while todo:
        key = todo.pop()
        if key not in seen:
            seen.add(key)
            todo.extend(targets[key])
    require(seen == set(bodies), "disconnected functions", sorted(set(bodies) - seen))
    modules.external = foreign.inventory(c, rust, modules, source)
    calls = dispatch.projected(c, modules, instances)
    modules.calls = calls
    for key, fn in bodies.items():
        for j in reachable(fn):
            if "Drop" in fn.blocks[j]["terminator"]["kind"]:
                dispatch.cleanup(c, instances[key], j)
    modules.support = {
        "UllbcGlobals": static_data.generate(c, rust, modules, names=GLOBALS, opaque={4, 5, 279},
                                              usize_max=279, gold_id=5),
        "UllbcCoercions": ullbc.layouts(c, modules),
        "UllbcBorrow": borrow_paths.generate(c, modules, instances),
        "UllbcTraits": ullbc.implementations(c, modules, instances, calls),
        "UllbcResults": ullbc.results(c, modules, instances, calls),
        "UllbcVectors": ullbc.vectors(c, modules, instances, calls),
        "UllbcHashes": ullbc.hashes(c, modules, instances, calls, digest_id=3),
    }
    return outputs, modules


def sources(modules, prefix, namespace):
    """Share the ordinary verifier's syntax, projection and control certificates."""
    parts = [item for group in modules.values() for item in group]
    files = {**mir.generate(modules, parts), **ullbc.programs(modules, parts), **modules.support,
             **dataflow.generate(modules, parts, generate.packed),
             "Ranks": joint_ranks.generate(parts),
             "External": foreign.generate(modules.external, parts, calls=modules.calls)}
    for name, text in files.items():
        yield name, (text.replace("import " + mir.NS + ".Library", "import " + prefix + "Table")
                     .replace("import " + mir.NS + ".Surface", "import " + prefix + "Roots")
                     .replace("import " + mir.NS + ".", "import " + prefix)
                     .replace(mir.NS, namespace)
                     .replace("scripts/check-hayate-source.py", "scripts/check-hayate-joint-surface.py"))
