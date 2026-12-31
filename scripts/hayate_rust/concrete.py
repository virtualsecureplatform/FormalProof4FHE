"""Resolve the four concrete, monomorphized release call graphs.

The item path alone is insufficient. Charon can give trait forwards,
inherent methods, and instances with different type parameters the
same printed path. Resolve regular calls by their ULLBC definition IDs.
"""
from collections import defaultdict
import hashlib
import json
from pathlib import Path

from . import assertions, assignments, borrow_paths, dispatch, entry_abi, foreign, indexing, initialized, literals, loans, messages, mir, proof_memory, proofs, return_needs, return_types, static_data, support, switches, tag_reads, ullbc, values as registers, words
from .arguments import Operands
from .effects import ALT_DIGEST, HASH_OPS, PARALLEL, extend, hash_instance, monitor, parallel_trace
from .plans import PLANS, ROOTS
from .project import Crate, Function, graph, path, pick, relabel_types, require


GOLD = "algebra::goldilocks::Goldilocks"
EXT = "algebra::extension::binomial_extension::BinomialExtensionField"
SHAKE = "pcs::utils::hash::Shake256Hash"
WHIR = "pcs::matrix_weighted::whir::Parameters"
STACKED = "snarks::packed_extension_lookup::canonical::mult_gkr::StackedVirtualPcs"
EXAMPLE = "hayate_verifiers"


def instance(item):
    return item["item_meta"]["name"][-1]["Instantiated"]["skip_binder"]


def verify_types(crate, decl):
    def arguments(ty):
        return instance(crate.types[crate.resolve(ty)["Adt"]["id"]["Adt"]])

    def types(xs):
        return [crate.resolve(x) for x in xs]

    ts = instance(decl)["types"]
    require(list(map(crate.ty_name, ts)) == [GOLD, EXT, SHAKE, WHIR], path(decl), "wrong instance")
    e = arguments(ts[1])
    p = arguments(ts[3])
    require(types(e["types"]) == types(ts[:1]) and len(e["const_generics"]) == 1
            and e["const_generics"][0]["kind"] == {"Literal": {"Scalar": {"Unsigned": ["Usize", "6"]}}}
            and types(p["types"]) == types(ts[:2]) and not p["const_generics"],
            path(decl), "wrong extension or PCS")


def overload(c, key, f):
    if key in {"plainEntry", "liftEntry"}:
        if f["src"] != "TopLevel":
            require("TraitImpl" in f["src"], key)
            return key + "Trait"
    if key == "algebra":
        backend = c.ty_name(instance(f)["types"][3])
        require(backend in {STACKED, WHIR}, key, backend)
        if backend == STACKED:
            return "stackedAlgebra"
    if key in {"lift", "plain", "liftChecks", "plainChecks", "liftStep", "plainStep"}:
        weight = c.ty_name(instance(f)["types"][3])
        if weight.startswith("pcs::matrix_weighted::whir::impl::verify_deferred_multi_root_inner::"):
            return key + "OutsideFold"
        if weight.startswith(("pcs::matrix_weighted::whir::batchfold::verify_zk::",
                              "pcs::whir::verify_zk::")):
            # Deferred dispatch for this profile rules out the ZK wrapper.
            return None
        require(weight.startswith(("pcs::matrix_weighted::whir::batchfold::verify::",
                                   "pcs::matrix_weighted::whir::batchfold::verify_plain::")),
                key, weight)
    return key


def source(crate, item, rust):
    """The source digest is for review. Normal control flow comes from ULLBC."""
    meta = item["item_meta"]
    if meta["source_text"]:
        return meta["source_text"]
    # For a dependency rustc gives the signature span but omits the text.
    span = meta["span"]["data"]
    local = crate.mod["files"][span["file_id"]]["name"]["Local"]
    file = (rust / local).resolve()
    require(file.is_relative_to(rust) and file.suffix == ".rs", local)
    lines = file.read_text().splitlines()
    lo, col = span["beg"]["line"] - 1, span["beg"]["col"]
    if lines[lo][col:].startswith(("|fields| hash_value_fixed", "|prefix| final_cube(")):
        return lines[lo][col:]
    if lines[lo][col:].startswith(("|g, data, proof|", "|g, input_pp, inputs|", "|g, ext_shape, extractions|")):
        indent = len(lines[lo]) - len(lines[lo].lstrip())
        hi = next(i for i in range(lo + 1, len(lines))
                  if lines[i] in (" " * indent + "},", " " * indent + "})?;"))
        return "\n".join(lines[lo:hi+1])[col:]
    if lines[lo][col:].startswith("|g| {"):
        hi = lines.index("    })", lo + 1)
        return "\n".join(lines[lo:hi+1])[col:]
    if lines[lo][col:].startswith("|(g_idx, (tree_root, members))|"):
        indent = len(lines[lo]) - len(lines[lo].lstrip())
        hi = lines.index(" " * indent + "})?;", lo + 1)
        return "\n".join(lines[lo:hi+1])[col:]
    if lines[lo][col:].startswith(("|round: usize,", "|unique_indices: &[usize],")):
        hi = lines.index("    };", span["end"]["line"])
        return "\n".join(lines[lo:hi+1])[col:]
    require(lines[lo].startswith(" " * col) and "fn " in lines[lo], local, span)
    hi = lines.index(" " * col + "}", span["end"]["line"])
    return "\n".join(lines[lo:hi+1])[col:]


def regular(block):
    call = block["terminator"]["kind"]["Call"]["call"]
    return call["func"].get("Regular", {}).get("kind", {}).get("Fun", {}).get("Regular")


def inventory(c, rust):
    result, keys = {}, {}
    specs = {key: suffix for component in PLANS.values() for key, (suffix, _) in component.items()}
    for item in c.functions:
        if not item or "Unstructured" not in item["body"]:
            continue
        name = path(item)
        for raw, suffix in specs.items():
            if not name.endswith("::" + suffix) or raw.endswith(("Trait", "OutsideFold")) or raw == "stackedAlgebra":
                continue
            if raw.startswith("call") and name != EXAMPLE + "::" + suffix:
                continue
            if raw in {"liftStep", "plainStep"}:
                ref = c.resolve(item["signature"]["inputs"][0])["Ref"]
                require(ref[2] == "Mut", name)
                if not source(c, item, rust).startswith("|round: usize,"):
                    continue
            key = overload(c, raw, item)
            if key is None:
                continue
            body = item["body"]["Unstructured"]
            require(key not in result and item["def_id"] not in keys, key, name, "duplicate instance")
            require(c.ty_name(item["signature"]["output"]) == "core::result::Result", key)
            # Disambiguate only overloaded destinations. The actual caller
            # uses an ID checked against the inventory below.
            symbol = name if key == raw else name + "<" + key + ">"
            result[key] = Function(key, symbol, body["body"], body["locals"]["locals"],
                                   source(c, item, rust), len(item["signature"]["inputs"]))
            keys[item["def_id"]] = key
    require(set(result) == set(specs), "missing concrete bodies", sorted(set(specs) - set(result)))
    return result, keys

def visitor(c, item, steps):
    """Recover the unique FnMut implementation used inside the visitor."""
    ref = c.resolve(item["signature"]["inputs"][5])["Ref"]
    require(ref[2] == "Mut", "round visitor must preserve the callback state", ref)
    slot = c.resolve(ref[1])["Adt"]["id"]
    impls = []
    for b in item["body"]["Unstructured"]["body"]:
        term = b["terminator"]["kind"]
        if "Call" not in term:
            continue
        call = term["Call"]["call"]
        if c.callee(call) == "core::ops::function::FnMut::call_mut":
            ref, method = call["func"]["Regular"]["kind"]["Trait"]
            impl = c.resolve(ref)["kind"]["TraitImpl"]["id"]
            impls.append((impl, method))
    require(len(impls) == 1, impls)
    result = []
    for key, step in steps.items():
        if key.startswith(("liftStep", "plainStep")):
            src = step["src"]["TraitImpl"]
            if (src["impl_ref"]["id"], src["item_id"]["Method"]) == impls[0]:
                self_ty = c.resolve(step["signature"]["inputs"][0])["Ref"][1]
                require(c.resolve(self_ty)["Adt"]["id"] == slot, key)
                result.append(key)
    require(len(result) == 1, slot, result)
    return result[0]


def concrete(c, rust):
    require(c.mod["crate_name"] == EXAMPLE and c.mod["options"]["monomorphize"], EXAMPLE)
    bodies, keys = inventory(c, rust)
    instances = {key: c.functions[i] for i, key in keys.items()}
    for key, _ in ROOTS.values():
        verify_types(c, instances[key])
    scalar = c.resolve(instance(instances["v16"])["types"][1])
    start = [i for i, key in keys.items() if key.startswith("call")]
    extra, trace = extend(c, rust, bodies, keys, start, source, visitor)
    instances = {key: c.functions[i] for i, key in keys.items()}
    modules, targets = mir.Modules(), defaultdict(set)
    modules.ullbc_layout = ullbc.layout(c)
    modules.ullbc = {}
    modules.tag_reads = {}
    modules.assertions = {}
    modules.indexing = {}
    modules.words = {}
    modules.live_words = {}
    modules.word_inputs = {}
    entry_abi.check(c, instances)
    entry_abi.sources(rust)
    modules.proofs = proofs.generate(c, instances)
    modules.proof_memory = proof_memory.generate(c, instances)
    modules.returns = {k: return_types.shape(c, k, f) for k, f in instances.items()}
    regular_names = {path(item) for item in instances.values()}
    groups = dict(PLANS)
    ready = groups.pop("ready")
    for i in range(0, len(extra), 16):
        groups["assist" + str(i // 16)] = dict(list(extra.items())[i:i+16])
    groups["ready"] = ready
    for group, entries in groups.items():
        modules[group] = []
        for key, (_, spec) in entries.items():
            f = bodies[key]
            plan, selected, names = pick(f, c, spec)
            events = trace.get(key, {})
            monitor(f, events, plan, selected, names)
            for i, (j, target) in events.items():
                if i in selected and (
                        c.ty_name(c.functions[j]["signature"]["output"]) == "core::result::Result"):
                    _, label, name, line = selected[i]
                    selected[i] = "call", label, name, line
            sinks, hints = {}, {}
            returns_result = c.ty_name(instances[key]["signature"]["output"]) == "core::result::Result"
            edges = graph(c, f, selected, sinks, check_result=returns_result, hints=hints)
            operands = Operands(c, f, selected)
            repeated = {i: label for i, (_, label, name, _) in selected.items() if name == PARALLEL}
            callbacks = {}
            for index, letter in repeated.items():
                callbacks[letter] = len(names) + 1
                names["+worker" + str(index)] = callbacks[letter]
                for loop, _ in plan:
                    loop.append(callbacks[letter])
            parallel_trace(edges, callbacks)
            args = {i: operands.site(i) for i in selected}
            guards = operands.guards(sinks)
            for i, (action, letter, name, line) in list(selected.items()):
                if name.startswith("mir::"):
                    continue
                callee = regular(f.blocks[i])
                if i in events:
                    callee = events[i][0]
                    require(events[i][1] == name, f.key, i, events[i][1], name)
                if callee in keys:
                    other = keys[callee]
                    if i in repeated:
                        require(name == PARALLEL and action == "call", key, i)
                        # The Fn receives its environment by shared reference,
                        # and the enumerated group as a separate argument.
                        values, _ = args[i]
                        require(len(values) == 2, key, i)
                        # Keep the actual try_for_each result test. Each
                        # worker invocation is a separate event before it.
                        args[-i-1] = ([values[1], None], None)
                        selected[-i-1] = "visit", callbacks[letter], bodies[other].full_name, line
                        targets[key].add(other)
                        continue
                    require(path(c.functions[callee]) == name or
                            (name.startswith("core::ops::function::") and i in events), key, i, callee)
                    if name == "pcs::whir::visit_whir_rounds" and spec:
                        step = visitor(c, c.functions[callee], instances)
                        require(key.replace("Checks", "Step") == step, key, step)
                    selected[i] = action, letter, bodies[other].full_name, line
                    targets[key].add(other)
                elif name in HASH_OPS or name == ALT_DIGEST:
                    selected[i] = action, letter, hash_instance(c, instances[key], callee, name), line
                elif key in {"batchFold", "batchFoldPlain"} and name == "core::cmp::PartialEq::ne":
                    args_ne = instance(c.functions[callee])["types"]
                    require(list(map(c.resolve, args_ne)) == [scalar, scalar], key, "wrong terminal type")
                    selected[i] = action, letter, name + "<GoldilocksExtension6>", line
                else:
                    require(name not in regular_names, key, i, name, "unresolved concrete callee")
            modules.assertions[key] = assertions.inventory(c, f)
            modules.indexing[key] = indexing.inventory(c, f, modules.assertions[key])
            modules.ullbc[key] = ullbc.body(c, f, instances[key])
            modules.blocks[key] = mir.rows(c, f, selected, args, sinks, hints, returns_result)
            item = (f, edges, plan, selected, names, args, guards)
            eqs = registers.Equations(c, item)
            modules.equations[key] = eqs.terms(sinks)
            modules.writes[key] = assignments.data(eqs, modules.equations[key][1])
            modules.entries[key] = initialized.entries(eqs, modules.writes[key], returns_result)
            modules.switches[key] = switches.program(eqs, sinks, returns_result)
            modules.words[key] = words.inventory(
                c, f, selected, modules.switches[key], modules.returns[key][3])
            modules.tag_reads[key] = tag_reads.hints(eqs, modules.switches[key][3], returns_result)
            modules.live_words[key] = tag_reads.hints(
                eqs, modules.switches[key][3], returns_result,
                writes=modules.words[key], tests=modules.assertions[key])
            modules.word_inputs[key] = words.inputs(c, f, instances[key])
            modules[group].append(item)
            print(f"  {key:23} {len(edges):4} edges, {len(selected):3} sites", flush=True)
    roots = {"call" + name.capitalize(): key for name, (key, _) in ROOTS.items()}
    for name, (key, _) in ROOTS.items():
        roots["callReady" + name.capitalize()] = "serve" + name.capitalize()
        roots["serve" + name.capitalize()] = key
    for name, key in roots.items():
        require(targets[name] == {key}, name, targets[name])
    seen, todo = set(), list(roots)
    while todo:
        key = todo.pop()
        if key not in seen:
            seen.add(key)
            todo.extend(targets[key])
    require(seen == set(bodies), "disconnected functions", sorted(set(bodies) - seen))
    modules.ullbc_coercions = ullbc.layouts(c, modules)
    modules.ullbc_globals = static_data.generate(c, rust, modules)
    modules.external = foreign.inventory(c, rust, modules, source)
    calls = dispatch.projected(c, modules, instances)
    modules.ullbc_borrow = borrow_paths.generate(c, modules, instances)
    modules.ullbc_workers = ullbc.workers(c, modules, instances, calls)
    modules.ullbc_results = ullbc.results(c, modules, instances, calls)
    modules.ullbc_vectors = ullbc.vectors(c, modules, instances, calls)
    modules.ullbc_hashes = ullbc.hashes(c, modules, instances, calls)
    ullbc.table_helpers(c, modules, instances, calls)
    ullbc.slice_tests(c, modules, instances, calls)
    ullbc.fixed_serializers(c, modules, instances, calls)
    modules.ullbc_digest_adapters = ullbc.digest_helpers(c, modules, instances, calls)
    modules.ullbc_needs = return_needs.generate(c, modules)
    modules.ullbc_traits = ullbc.implementations(c, modules, instances, calls)
    modules.support = support.inventory(c, modules, instances, calls)
    modules.loans = loans.solve(c, modules)
    modules.messages = messages.generate(c, modules)
    modules.literals = literals.generate(c, rust, modules, instance(instances["v16"])["types"])
    return modules


def verifier_types(c):
    """Retain the type numbering used by the checked WHIR instruction sites.

    Shared Rust helpers changed two gaps in Charon's sparse intern table.
    Check the entire original type table after the bijection, including
    all nested references. Declaration IDs, layouts, literals and locals
    are outside the renaming.
    """
    expected = "9ad14a60b6245049177a68f1c5e0b5c0f70e13a47631ce1b903633cc7b585c91"

    def digest():
        return hashlib.sha256(json.dumps(c.ids, sort_keys=True, separators=(",", ":")).encode()).hexdigest()

    if digest() != expected:
        relabel_types(c, {i: i - (4 if i >= 18929 else 3 if i >= 2735 else 0) for i in c.ids})
    require(digest() == expected, "changed WHIR verifier type table")


def extract(file, rust):
    c = Crate(Path(file))
    verifier_types(c)
    return concrete(c, Path(rust).resolve())
