"""Select the transitive release callers of the transcript and digest APIs.

Resolve Rust closure shims by trait implementation and method ID. Reject
an effectful closure that is only reachable via an opaque iterator. Keep
both branches of mode checks, including the non-classical fallback.
"""
from collections import Counter, defaultdict

from .project import Function, normal, path, reachable, require, root

TRANSCRIPT = "helper::transcript::impl::"
MESSAGES = {
    "append_message", "get_challenge", "get_vec_challenge", "get_challenge_bytes",
    "fork_classical_extension", "finish_classical_child", "new_classical",
    "new_classical_atomic_ntt", "new_classical_atomic_phases",
    "new_classical_atomic_zerocheck", "new_classical_atomic_columns",
    "new_direct_extension",
}
OBSERVERS = {
    "is_classical", "uses_atomic_joint_projections", "uses_atomic_ntt_rows",
    "uses_atomic_zerocheck", "uses_atomic_brakedown_columns",
}


PARALLEL = "rayon::iter::ParallelIterator::try_for_each"
HASH = "pcs::utils::hash::"
HASH_OPS = {HASH + "Hash::new", HASH + "impl::update_hash_value", HASH + "impl::output_reset"}
CUBE = "pcs::matrix_weighted::whir::batchfold::final_cube"
CHECKS = {"pcs::whir::" + name for name in (
    "whir_final_cosets", "whir_plain_total", "whir_lift_total",
)}
SCHEDULE = "snarks::virtual_schedule::checked"
ASSEMBLY = "snarks::virtual_schedule::assemble"
KEY_FLOW = "snarks::packed_key_switch::canonical::protocol::"
QUERY_VALUES = KEY_FLOW + "query_values"
ROTATION_TAIL = "snarks::packed_pbs::canonical::rotation_tail"
PREFIX_STAGES = "snarks::packed_pbs::canonical::prefix_checks::stages"
BASIS = "snarks::packed_decomposition::impl::radix"
ENCODE_BASE = "snarks::packed_pbs::canonical::usize_to_field_pbs"
FRONTEND = {"snarks::packed_pbs::public_inputs", "snarks::packed_pbs::canonical::prefix_inputs",
            "snarks::packed_accumulator::impl::new", "snarks::packed_pbs::canonical::impl::borrowed"}
HANDOFF = {"snarks::packed_pbs::canonical::handoff::" + name for name in (
    "collect_statements", "batch_outputs", "prefix_outputs")}
SWITCH_FLOW = {KEY_FLOW + "checked::" + name for name in (
    "endpoint", "batch", "known", "all_known", "factors")}
PRODUCT_EDGES = {KEY_FLOW + "key_inputs", KEY_FLOW + "key_outputs", QUERY_VALUES, ROTATION_TAIL}
ONE_PRODUCT = "snarks::packed_relation::single_claim"
ROOT_LISTS = {"snarks::virtual_schedule::direct_roots", "snarks::virtual_schedule::batch_roots"}
DIGITS = {
    "snarks::packed_pbs::impl::decomposition",
    "snarks::packed_decomposition::impl::num_digits",
    "snarks::packed_key_switch::impl::digits",
    "snarks::packed_key_switch::impl::decomposition",
}
DECOMPOSITION = "snarks::packed_decomposition::"
REGISTRY = DECOMPOSITION + "canonical::gkr::registry::"
PROJECTION = DECOMPOSITION + "canonical::gkr::projection::"
NEW_CONFIG = DECOMPOSITION + "impl::new"
GATE_QUERY = "snarks::packed_extension::scalar_query"
GATE_CALLS = {REGISTRY + "virtual_requests", GATE_QUERY, PROJECTION + "matches", NEW_CONFIG}
GATE_HELPERS = GATE_CALLS | {
    REGISTRY + "ordered_sources", PROJECTION + "split_point",
    DECOMPOSITION + "canonical::gkr::is_goldilocks_radix8",
    "snarks::packed_extension_lookup::canonical::mult_gkr::stacked_oracles",
}
GATE_VERIFIERS = {
    DECOMPOSITION + "canonical::gkr::" + f for f in (
        "verify_pair_virtual_deferred", "verify_single_virtual_deferred",
        "verify_batch_pair_virtual_fused_round_outer_deferred", "verify_batch_single_virtual_fused_deferred",
    )
} | {"snarks::packed_extension_lookup::canonical::mult_gkr::verify_stacked_virtual"}
HELPERS = {REGISTRY + "digit_oracles", "snarks::packed_oracle::key_columns"} | {"pcs::whir::" + name for name in (
    "lift_row_layout", "shared_claim", "lift_claim", "whir_start", "whir_replies", "whir_shift", "whir_next",
)} | CHECKS | {"snarks::packed_extension_lookup::canonical::mult_gkr::used_slots",
               CUBE, SCHEDULE, ASSEMBLY, *ROOT_LISTS, ONE_PRODUCT, *PRODUCT_EDGES, *SWITCH_FLOW, *HANDOFF, *FRONTEND, PREFIX_STAGES,
               "pcs::matrix_weighted::whir::deferred::transforms",
               "pcs::matrix_weighted::whir::batchfold::verify_opening_sizes"}
ALT_DIGEST = "digest::digest::impl::digest"
PROFILE = "pcs::classical_profile::impl::id"
SHAPES = {
    "snarks::packed_pbs::canonical::shape",
    "snarks::packed_key_switch::product_shape_dimensions",
    "snarks::packed_key_switch::extraction_shape_dimensions",
    "snarks::packed_monomial::product_shape",
    "snarks::packed_relation::canonical_shape",
}
TAGGED = {
    "snarks::packed_extension_lookup::canonical::mult_gkr::impl::context": "stackDigest",
    "snarks::packed_extension_lookup::canonical::mult_gkr::stacked_virtual_slot_commitments": "slotDigests",
    "pcs::matrix_weighted::whir::impl::context": "matrixContext",
    "pcs::matrix_weighted::whir::impl::context_digest": "matrixDigest",
    "snarks::packed_pbs::canonical::contexts": "parentContexts",
    "snarks::packed_bootstrap_key::canonical::public_oracles": "mainOracles",
    "snarks::packed_key_switch::canonical::public_oracles": "switchOracles",
    "snarks::packed_oracle::parameter_contexts": "paramContexts",
    "snarks::virtual_queries::point": "matrixPoint",
    "snarks::packed_accumulator::bind_virtual_cmux_backend": "accBind",
    "snarks::packed_key_switch::canonical::protocol::bind_virtual_input_ntt": "inputBind",
    "snarks::packed_key_switch::canonical::protocol::virtual_public_input_query": "knownPoint",
    "snarks::packed_key_switch::canonical::protocol::folded::fold_weights": "taus",
    "snarks::packed_decomposition::canonical::gkr::bind_virtual_digits": "virtualBind",
    "snarks::packed_extension_lookup::child": "lookupChild",
    "snarks::packed_extension_lookup::finish_child": "lookupFinish",
    "snarks::packed_extension_lookup::tuple_draw": "tupleDraw",
    "snarks::packed_extension_lookup::canonical::mult_gkr::child_mult": "multChild",
    **{"snarks::packed_extension_lookup::canonical::mult_gkr::verifier::" + name: key
       for name, key in (
           ("top_products", "topProducts"), ("repeated_products", "repeatProducts"),
           ("begin_tree", "startProducts"), ("verify_layers", "productLayers"),
           ("transition", "productLayer"), ("cubic_rounds", "productCubics"),
       )},
    "pcs::matrix_weighted::whir::deferred::plain_gamma": "plainGamma",
    "pcs::matrix_weighted::whir::deferred::lift_gamma": "liftGamma",
    "pcs::matrix_weighted::whir::impl::begin_deferred_transcript": "beginDeferred",
    "pcs::matrix_weighted::whir::batchfold::sparse_weights": "stageWeights",
    "pcs::matrix_weighted::whir::batchfold::verify_plain::impl::call_once": "plainCube",
    "pcs::matrix_weighted::whir::batchfold::verify::impl::call_once": "liftCube",
    "pcs::matrix_weighted::whir::batchfold::verify_zk::impl::call_once": "hiddenCube",
    "pcs::matrix_weighted::whir::batchfold::verify_point": "variablePoint",
    "pcs::matrix_weighted::whir::batchfold::challenge": "variableStep",
    "pcs::whir::verify_sumcheck_rounds": "quadraticSteps",
    "pcs::classical_profile::impl::parent_transcript": "trustedParent",
    "pcs::utils::merkle_tree::impl::check_multi": "multiPath",
    "pcs::utils::hash::Hash::hash_internal_node": "internalNode",
    "pcs::whir::verify_table_paths::impl::call": "tableCallback",
    "pcs::whir::draw_whir_rows": "drawRows",
    "pcs::whir::verify_table_group": "tableWorker",
    "pcs::whir::verify_table_paths": "tablePaths",
    "pcs::whir::table_hashes": "tableLeaves",
    "pcs::whir::hash_table_block": "tableBlock",
    "pcs::whir::verify_table_roots": "commitRoots",
    "pcs::whir::resolve_lift_groups": "rootGroups",
    "pcs::whir::sample_indices": "indices",
    "pcs::whir::verify_pow": "proofOfWork",
    "pcs::whir::sample_ext_challenge": "extensionCoin",
    "pcs::whir::verify_ext_opening": "extensionPath",
    "pcs::whir::hash_ext_block": "extensionHash",
    PROFILE: "profileHash",
}


def hash_instance(c, caller, j, name):
    if name == ALT_DIGEST:
        require(path(caller) == PROFILE, "unexpected alternative digest", j)
        return name
    if name.endswith("::new"):
        ty = c.functions[j]["signature"]["output"]
    else:
        ref = c.resolve(c.functions[j]["signature"]["inputs"][0])["Ref"]
        require(ref[2] == "Mut", j, name)
        ty = ref[1]
    actual = c.ty_name(ty)
    if actual != HASH + "Shake256Hash":
        require(path(caller) == PROFILE and actual == HASH + "Blake3Hash",
                "unexpected hash instance", actual, path(caller))
        return name + "<Blake3Hash>"
    return name


def adt(c, ty):
    return c.resolve(ty)["Adt"]["id"]["Adt"]


def parallel(c, f, j):
    """Find the Fn implementation of the exact parallel iterator callback."""
    signature = c.functions[j]["signature"]
    require(len(signature["inputs"]) == 2 and path(c.functions[j]) == PARALLEL, j)
    ty = signature["inputs"][1]
    require("::closure" in c.ty_name(ty), j)
    closure_id = adt(c, ty)
    candidates = []
    for impl in c.functions:
        if not impl or "Unstructured" not in impl["body"] or not path(impl).endswith("::impl::call"):
            continue
        formals = impl["signature"]["inputs"]
        if len(formals) != 2:
            continue
        ref = c.resolve(formals[0]).get("Ref")
        if ref and ref[2] == "Shared" and c.resolve(ref[1]).get("Adt", {}).get("id") == {"Adt": closure_id}:
            candidates.append(impl["def_id"])
    require(len(candidates) == 1, path(f), j, candidates)
    return candidates[0]


def parallel_trace(edges, labels):
    """A whole callback at each visit, in an arbitrary sequential order.

    Parallel reads here have immutable inputs. A successful try_for_each
    is covered by any linearization of its callbacks. This control
    projection forgets the iteration count and the worker assignment.
    """
    done = set()
    for i, op, j in list(edges):
        if op[0] == "call" and op[1] in labels:
            require(op[1] not in done and i != j, i, op, j)
            done.add(op[1])
            edges.append((i, ("visit", labels[op[1]]), i))
    require(done == set(labels), done, labels)


def methods(c):
    result = defaultdict(list)
    for f in c.functions:
        if f and "TraitImpl" in f["src"] and "Unstructured" in f["body"]:
            src = f["src"]["TraitImpl"]
            if "Method" in src["item_id"]:
                result[src["impl_ref"]["id"], src["item_id"]["Method"]].append(f["def_id"])
    return result


def destination(c, impls, call):
    kind = call["func"].get("Regular", {}).get("kind", {})
    if "Trait" in kind:
        ref, method = kind["Trait"]
        info = c.resolve(ref)["kind"]
        if "TraitImpl" in info:
            targets = impls[info["TraitImpl"]["id"], method]
            if len(targets) == 1:
                return targets[0]
    return kind.get("Fun", {}).get("Regular")


def source_calls(c, impls, f):
    for i, block in enumerate(f["body"]["Unstructured"]["body"]):
        term = block["terminator"]["kind"]
        if "Call" in term:
            call = term["Call"]["call"]
            yield i, destination(c, impls, call), c.callee(call)


def closure(kids, todo):
    seen = set()
    while todo:
        k = todo.pop()
        if k not in seen:
            seen.add(k)
            todo.extend(kids[k])
    return seen


def le_bytes(c, f, i):
    """Recognize only the immutable, single-writer chain from FIXED_LE_BYTES."""
    require(path(f) == "pcs::whir::hash_plain_group_leaf", path(f), i)
    blocks = f["body"]["Unstructured"]["body"]
    values = defaultdict(list)
    for block in blocks:
        for statement in block["statements"]:
            if "Assign" in statement["kind"]:
                lhs, rhs = statement["kind"]["Assign"]
                values[root(lhs)].append(rhs)
                if "Ref" in rhs and rhs["Ref"]["kind"] != "Shared":
                    values[root(rhs["Ref"]["place"])].append(None)
                if "RawPtr" in rhs:
                    values[root(rhs["RawPtr"]["place"])].append(None)
        if "Call" in block["terminator"]["kind"]:
            values[root(block["terminator"]["kind"]["Call"]["call"]["dest"])].append(None)
    def copied(place):
        value, = values[place["kind"]["Local"]]
        return value["Use"][0]["Copy"]

    call = blocks[i]["terminator"]["kind"]["Call"]["call"]
    tmp = copied(call["func"]["Dynamic"]["Move"])
    base, how = copied(tmp)["kind"]["Projection"]
    require(how["Field"][0]["Adt"][1] == 1 and how["Field"][1] == 0, how)
    ident = copied(base)["kind"]["Global"]["id"]
    require(path(c.mod["global_decls"][ident]) == "algebra::goldilocks::impl::FIXED_LE_BYTES", ident)


def selection(c, start, *, boundary=None):
    impls = methods(c)
    leaves = {boundary, boundary.removesuffix("verify_deferred") + "context"} if boundary else set()
    trace, inverse = defaultdict(set), defaultdict(set)
    direct, calls = set(), {}
    for f in c.functions:
        if not f or "Unstructured" not in f["body"]:
            continue
        if path(f).split("::")[0] not in {c.mod["crate_name"], "snarks", "pcs", "sumcheck"}:
            continue
        # The nested projected verifier interprets all calls below its
        # entry. The profile and both forwarding methods run above it.
        if boundary and path(f).startswith("pcs::") and not (
                path(f).startswith("pcs::classical_profile::") or
                path(f).startswith(boundary + "_multi_root")):
            continue
        k = f["def_id"]
        calls[k] = {}
        for i, j, name in source_calls(c, impls, f):
            if name == PARALLEL:
                j = parallel(c, f, j)
            if name in HASH_OPS or name in {ALT_DIGEST, CUBE} or name in leaves:
                direct.add(k)
            calls[k][i] = j, name
            if name.startswith(TRANSCRIPT):
                leaf = name[len(TRANSCRIPT):]
                require(leaf in MESSAGES | OBSERVERS, k, i, name)
                if leaf in MESSAGES:
                    direct.add(k)
            if j is not None:
                trace[k].add(j)
                inverse[j].add(k)
    effect = closure(inverse, list(direct))
    active = closure(trace, list(start)) & effect
    # Charon instantiates wrappers for the other closure call modes.
    # Follow only the linear call_once -> call_mut -> call shim chain.
    # No opaque collection adapter may drop a digest or transcript call.
    for k in effect - active:
        j, seen = k, set()
        while j not in active:
            f = c.functions[j]
            require(j not in seen and j not in direct and
                    path(f).endswith(("::call_once", "::call_mut")) and
                    len(calls[j]) == 1 and len(trace[j] & effect) == 1,
                    "detached effect", path(f), j)
            seen.add(j)
            j, = trace[j] & effect
    chosen = {}
    for k in active:
        chosen[k] = {}
        for i, (j, name) in calls[k].items():
            if name == "<indirect>":
                le_bytes(c, c.functions[k], i)
                continue
            require(j is not None, "unresolved dispatch", path(c.functions[k]), i, name)
            observer = (name == TRANSCRIPT + "is_classical" and
                        path(c.functions[k]).endswith((
                            "::begin_deferred_transcript", "::packed_extension_lookup::child",
                            "::packed_extension_lookup::finish_child")))
            digits = (name in DIGITS and path(c.functions[k]).endswith((
                "::verify_batch_virtual_gkr_inner", "::verify_prefix_virtual_gkr_inner",
                "::verify_batch_virtual_fused_gkr_inner")))
            gate = (path(c.functions[k]) in GATE_VERIFIERS and
                    (name in GATE_HELPERS or name in DIGITS))
            terminal = (name == "sumcheck::packed_zero::impl::check" and path(c.functions[k]).endswith(
                "::verify_batch_virtual_fused_gkr_inner::impl::call_mut"))
            rotation_base = name in {BASIS, ENCODE_BASE} and path(c.functions[k]).endswith((
                "::verify_virtual_gkr_inner", "::verify_batch_virtual_gkr_inner",
                "::verify_prefix_virtual_gkr_inner"))
            if (rotation_base or terminal or gate or digits or name in SHAPES or j in active or name in HELPERS or name in HASH_OPS or name == ALT_DIGEST or name in leaves or observer or
                    (name.startswith(TRANSCRIPT) and name[len(TRANSCRIPT):] in MESSAGES)):
                chosen[k][i] = j, name
    return chosen


def extend(c, rust, bodies, keys, start, source, visitor, *, boundary=None):
    chosen = selection(c, start, boundary=boundary)
    instances = {key: c.functions[i] for i, key in keys.items()}
    seen = Counter(path(c.functions[k]) for k in chosen)
    lookup_names = {}
    for batch, tag in ((False, "direct"), (True, "stacked")):
        [algebra] = [k for k, v in keys.items() if v == ("stackedAlgebra" if batch else "algebra")]
        for dest, name in chosen[algebra].values():
            if name.endswith("::preflight"):
                lookup_names[dest] = tag + "Preflight"
                [issue] = [d for d, s in chosen[dest].values() if s.endswith("::issue_requests")]
                lookup_names[issue] = tag + "Issue"
                [bind] = [d for d, s in chosen[issue].values() if s.endswith("::bind")]
                lookup_names[bind] = tag + "Bind"
            if name.endswith("::unique_used_sources"):
                lookup_names[dest] = tag + "Used"
    require(len(lookup_names) == 8, "registry helper dispatch", lookup_names)
    # These two parameter digests specialize separate hash helpers,
    # although the two context methods have the same rendered path.
    formats = {"pcs::whir::hash_value": ("plainContext", "plainDigest"),
               "pcs::whir::hash_value_fixed": ("liftContext", "liftDigest")}
    for k, links in chosen.items():
        if path(c.functions[k]) == "pcs::whir::impl::context":
            [(target, label)] = links.values()
            require(label in formats, label)
            lookup_names[k], lookup_names[target] = formats.pop(label)
    if not boundary:
        require(not formats, "missing WHIR context", formats)
    names = {b.full_name for b in bodies.values()}
    # Follow the FnMut edge by the trait implementation ID. The two
    # key-switch closures have the same path and different argument types.
    visits = set()
    for caller, clauses in chosen.items():
        for target, method in clauses.values():
            if method != "snarks::virtual_queries::visit_gates":
                continue
            instance = c.functions[target]
            require(c.resolve(instance["signature"]["inputs"][3])["Ref"][2] == "Mut", target)
            [(step, call)] = chosen[target].values()
            require(call == "core::ops::function::FnMut::call_mut", target, step, call)
            names_at_step = {m.split("::")[-1] for _, m in chosen[step].values()}
            if keys[caller] == "fused":
                require("verify_virtual_cmux_deferred" in names_at_step, step)
                code = "rotation"
            else:
                require(keys[caller] == "keyBatch", caller)
                if "virtual_public_input_query" in names_at_step:
                    code = "known"
                else:
                    require({"verify", "check"} <= names_at_step, step)
                    code = "extract"
            require(code not in visits, code)
            visits.add(code)
            lookup_names[target] = code + "Loop"
            lookup_names[step] = code + "Step"
    require(visits == {"rotation", "known", "extract"}, visits)
    additions = {}
    extension = [dst for src, events in chosen.items()
                 if path(c.functions[src]) == "pcs::whir::hash_ext_block"
                 for dst, method in events.values() if method == "pcs::whir::hash_value_fixed"]
    require(len(extension) == (0 if boundary else 1), "extension leaf hash specialization", extension)
    for k in sorted(set(chosen) - set(keys)):
        f = c.functions[k]
        label = path(f)
        if label == "pcs::whir::visit_whir_rounds":
            # Recover each closure identity separately. A ZK instance
            # under the other dispatch branch has a different target.
            subs = [j for j, _ in chosen[k].values()]
            require(len(subs) == 1, label, subs)
            if subs[0] in keys:
                step = visitor(c, f, instances)
                require(keys[subs[0]] == step, label)
                label += "<" + step + ">"
        key = "extensionFixed" if k in extension else TAGGED.get(label, "helper" + str(len(additions)))
        key = lookup_names.get(k, key)
        require(key not in bodies, key, label)
        if label in names or seen[label] > 1:
            label += "<" + key + ">"
        require(label not in names, label)
        names.add(label)
        b = f["body"]["Unstructured"]
        bodies[key] = Function(key, label, b["body"], b["locals"]["locals"],
                               source(c, f, rust), len(f["signature"]["inputs"]))
        keys[k] = key
        additions[key] = (label, [])
    return additions, {keys[k]: links for k, links in chosen.items()}


def monitor(f, events, plan, selected, names):
    """Preserve each additional operation, including inside loops."""
    extras = []
    active = reachable(f)
    def phase(j):
        if j not in events:
            return 0
        name = events[j][1]
        if name == PREFIX_STAGES:
            return 14
        if name in {BASIS, ENCODE_BASE}:
            return 13
        if name in FRONTEND:
            return 12
        if name in HANDOFF:
            return 11
        if name in SWITCH_FLOW:
            return 10
        if name in PRODUCT_EDGES:
            return 9
        if name == ONE_PRODUCT:
            return 8
        if name in ROOT_LISTS:
            return 7
        if name == ASSEMBLY:
            return 6
        if name in SHAPES:
            return 5
        if name == REGISTRY + "digit_oracles":
            return 4
        if name in DIGITS:
            return 3
        if name in CHECKS or name == "core::ops::function::FnOnce::call_once":
            return 2
        return 1 if name in HELPERS or name in GATE_HELPERS else 0
    for i in sorted(active, key=phase):
        if i in events and i not in selected:
            _, name = events[i]
            t = f.blocks[i]["terminator"]
            l = len(names) + 1
            key = name if name in {BASIS, ENCODE_BASE} or name in SHAPES or name in HELPERS or name in DIGITS or name in GATE_HELPERS else "+event" + str(i)
            if key == QUERY_VALUES and key in names:
                key += "<extraction>"
            if f.key == "stageWeights" and key == CUBE and key in names:
                key += "<transform>"
            require(key not in names, f.key, key)
            names[key] = l
            extras.append(l)
            action = ("predicate" if name == "pcs::utils::merkle_tree::impl::check_multi"
                      or name in CHECKS else "call" if name in {SCHEDULE, ASSEMBLY, ROTATION_TAIL, BASIS,
                                "snarks::virtual_schedule::batch_roots"} or
                      name in FRONTEND and not name.endswith("::borrowed") or name in DIGITS or name in GATE_CALLS else "visit")
            selected[i] = action, l, name, t["span"]["data"]["beg"]["line"]
    if f.key == "batchFold":
        # Preserve the numbering of the shared sparse path. The ordered
        # certificate places the extra lift-only comparison before rho.
        require(extras == [10] and names["pcs::matrix_weighted::whir::batchfold::verify_opening_sizes"] == 10,
                f.key, names)
        plan[2][0].append(10)
        return
    retain = f.key in {"accumulator", "lookup", "hadamard", "pair", "single", "batchPair", "batchSingle"}
    if not extras and plan and not retain:
        return
    require(extras or retain, f.key, "empty helper")
    if "+return" not in names:
        l = len(names) + 1
        names["+return"] = l
        plan.append([[], [l]])
        for i in active:
            t = f.blocks[i]["terminator"]
            if t["kind"] == "Return":
                require(i not in selected, f.key, i)
                selected[i] = "visit", l, "mir::return", t["span"]["data"]["beg"]["line"]
    for loop, _ in plan:
        loop.extend(extras)
