"""Reviewed control requirements for the non-hiding PQ128 verifier.

A bare token requires a successful Result or a false comparison. A
leading ! requires a true predicate. A + records a normal return only.
A tuple lists the (possibly repeated) intervening checks and then the
required alternatives. Occurrences are numbered from zero in source order.
"""


def stages(*seq):
    return [("", item) if isinstance(item, str) else item for item in seq]


def entry(inner):
    return stages("+profile@0", "validate_field", "+profile@1", "+id",
                  "PartialEq::ne@0", "PartialEq::ne@1", "impls::impl::ne",
                  "+profile@2", "parent_transcript", "+append_message", "+parameters", inner)


OPEN = "verify_deferred_multi_root verify_deferred_multi_root_with_layouts"
ROT = ("version", "validate", "check_uniform_role0_context")
BATCH = (("validate_values", "+append_message@0"), "public_oracles",
         "+fold_weights",
         ("validate_values", "+shape"), "verify_shared", "+append_message@1",
         "verify_batch_pair_virtual_fused_round_outer_deferred")
GKR = stages("+append_message@0", "verify_stacked_virtual", "+append_message@1")

SNARKS = {
    "v16": ("classical::verify_v16_with_hash", entry("verify_virtual_gkr_inner")),
    "batch16": ("classical::verify_batch_v16_with_hash", entry("verify_batch_virtual_gkr_inner")),
    "wired": ("classical::verify_wired_v17_with_hash",
              stages("validate_and_resolve_wired_statements", "verify_v17_with_hash")),
    "v17": ("classical::verify_v17_with_hash", stages("nand_statements", "verify_v17_general_with_hash")),
    "general": ("classical::verify_v17_general_with_hash", entry("verify_prefix_virtual_gkr_inner")),
    "direct": ("verify_virtual_gkr_inner",
               stages(*ROT, "validate_values", "decomposition", "num_digits",
                      "+statement", "+borrowed", "public_inputs", "contexts",
                      "+append_message", "public_oracles", "verify_hadamard_deferred",
                      "verify_pair_virtual_deferred", "packed_accumulator::verify_virtual_cmux_deferred",
                      "canonical::verify_virtual_cmux_deferred", "build_role0_virtual_stage_claims",
                      "!deferred_witness_group +empty_trailer", OPEN, "verify_virtual_deferred")),
    "fused": ("verify_batch_virtual_gkr_inner",
              stages(*ROT, *BATCH,
                     "visit_gates", OPEN,
                     "verify_batch_virtual_fused")),
    "prefixed": ("verify_prefix_virtual_gkr_inner",
               stages(*ROT, ("validate_values prefix_inputs", "+append_message@0"),
                      *BATCH[1:], "verify_counted_prefix_monomial_batch",
                      "virtual_queries::point", "challenge_pair@0", "prefix_checks::final_answers",
                      ("challenge_pair@1", OPEN), "verify_batch_virtual_fused")),
    "hadamard": ("verify_hadamard_deferred", stages("verify_deferred_canonical")),
    "relation": ("packed_relation::verify_deferred_canonical",
                 stages("packed_zero::verify", "check")),
    "accumulator": ("packed_accumulator::verify_virtual_cmux_deferred",
                    stages("+cmux_public", "bind_virtual_cmux_backend", "accepted_cmux",
                           "+append_message")),
    "monomial": ("canonical::verify_virtual_cmux_deferred",
                 stages("bind_virtual_cmux", ("validate_values", "packed_zero::verify"),
                        "fused_terminal", "check", "+append_message")),
    "prefixMono": ("verify_counted_prefix_monomial_batch",
                   stages("prefix::checked_groups", ("validate_values", "+append_message@0"),
                          "packed_zero::verify", "prefix::terminal", "check",
                          "+append_message@1")),
    "pair": ("verify_pair_virtual_deferred",
             stages(("bind_virtual_digits", "num_digits"), "+is_goldilocks_radix8",
                    "!virtual_borrow_count", "+append_message",
                    "verify_deferred_with_virtual")),
    "batchPair": ("verify_batch_pair_virtual_fused_round_outer_deferred", GKR),
    "single": ("verify_single_virtual_deferred",
               stages("bind_virtual_digits", "num_digits", "+is_goldilocks_radix8",
                      "!virtual_borrow_count", "+append_message",
                      "verify_deferred_with_virtual")),
    "batchSingle": ("verify_batch_single_virtual_fused_deferred", GKR),
    "handoff": ("gkr::verify_virtual_deferred", stages("verify_virtual_deferred_gkr_inner")),
    "handoffs": ("gkr::verify_batch_virtual_fused", stages("verify_batch_virtual_fused_gkr_inner")),
    "key": ("verify_virtual_deferred_gkr_inner",
            stages("check_uniform_role2_context", "bind_virtual_input_ntt", "digits",
                   ("validate_values", "decomposition"), "virtual_public_input_query", "+append_message",
                   "public_oracles", "verify_deferred_canonical", "verify_single_virtual_deferred",
                   "packed_zero::verify", "check", "build_role2_virtual_stage_claims",
                   "!deferred_witness_group +empty_trailer", "verify_deferred_multi_root")),
    "keyBatch": ("verify_batch_virtual_fused_gkr_inner",
                 stages("check_uniform_role2_context", "public_oracles",
                        ("preflight validate_values", "+append_message@0"),
                        "visit_gates@0", "+append_message@1", "+fold_weights",
                        ("validate_values", "+product_shape_dimensions"), "verify_shared", "+append_message@2",
                        "verify_batch_single_virtual_fused_deferred",
                        "+extraction_shape_dimensions", "visit_gates@1", "verify_deferred_multi_root")),
}

LOOKUP = {
    "lookup": ("verify_deferred_with_virtual", stages("verify_inner_algebra")),
    "stacked": ("verify_stacked_virtual",
                stages("+stacked_virtual_slot_commitments", "verify_inner_algebra")),
    "algebra": ("verify_inner_algebra",
                stages("canonical_requests", "preflight", "!correct_totals", "+child_mult",
                       "top_products", "+begin_tree",
                       ("+append_message@1 +get_challenge", "verify_layers@0 verify_layers@1"),
                       ("validate_values", "scalar_query"), "project_terminal", "!terminal",
                       "+append_message@2", "+finish_child", "unique_used_sources", "selected_claims")),
}

ZERO = {
    "zero": ("packed_zero::verify", stages("verify_with_rounds")),
    "packedRounds": ("packed::verify_with_rounds",
                     stages("validate", "!proof_dimensions", "bind", "verify_rounds")),
    "packedVisits": ("packed::verify_rounds",
                     stages(("check_round +append_message +get_vec_challenge +round_values challenge_pair",
                             "+return"))),
    "round": ("packed::check_round", stages(("!eq", "+return"))),
    "zeroRounds": ("packed_zero::verify_with_rounds",
                   stages("bind", "check_first", "+sample_points", "reduce",
                          "packed::verify_with_rounds", "+evaluate_public_equality")),
}

PCS = {
    "batchFold": ("batchfold::verify",
                  stages("dimension@0", "dimension@1", "+get_challenge", "+statement",
                         "+verify_point", "sparse_weights", "+sparse_terminal", "ne",
                         "lift_verify_multi_root")),
    "batchFoldPlain": ("batchfold::verify_plain",
                       stages("dimension@0", "dimension@1", "+get_challenge", "+plain_statement",
                              "+verify_point", "sparse_weights", "+sparse_terminal", "ne",
                              "verify_shared_multi_root")),
    "lift": ("whir::lift_verify_multi_root", stages("lift_verify_multi_root_inner")),
    "plain": ("whir::verify_shared_multi_root", stages("verify_shared_multi_root_inner")),
    "liftChecks": ("whir::lift_verify_multi_root_inner",
                   stages("resolve_lift_groups", "verify_sumcheck_rounds", "visit_whir_rounds",
                          "verify_pow", "+sample_indices", "+ranked_queries", ("verify_ext_opening verify_batch_tail_eval",
                           "+return"))),
    "plainChecks": ("whir::verify_shared_multi_root_inner",
                    stages("resolve_lift_groups", "verify_sumcheck_rounds", "visit_whir_rounds",
                           "verify_pow", "+sample_indices", "+ranked_queries", ("verify_ext_opening", "+return"))),
}

ROUNDS = {
    "plainStep": ("verify_shared_multi_root_inner::impl::call_mut",
                  stages("+sample_ext_challenge@0", ("+sample_ext_challenge@1", "verify_pow"),
                         "+sample_indices", "+sample_ext_challenge@2", "+ranked_queries", ("verify_ext_opening", "verify_sumcheck_rounds_beep"))),
    "liftStep": ("lift_verify_multi_root_inner::impl::call_mut",
                 stages("+sample_ext_challenge@0", ("+sample_ext_challenge@1", "verify_pow"),
                        "+sample_indices", "+sample_ext_challenge@2", "+ranked_queries", ("verify_ext_opening verify_batch_tail_eval",
                         "verify_sumcheck_rounds_beep"))),
    "beep": ("whir::verify_sumcheck_rounds_beep",
             stages("verify_sumcheck_rounds +slice::impl::len@0", "+return")),
}

DISPATCH = {
    "plainEntry": ("verify_deferred_multi_root", stages("verify_deferred_multi_root_inner")),
    "liftEntry": ("verify_deferred_multi_root_with_layouts",
                  stages("verify_deferred_multi_root_inner")),
    "dispatch": ("verify_deferred_multi_root_inner",
                 stages("+commitments", "canonical_stage_queries", "map_queries",
                        "registered_values", "+index_sets",
                        ("deferred_lift_layouts physical_rows", "+begin_deferred_transcript"),
                        ("+plain_gamma +lift_gamma",
                         "verify_plain batchfold::verify verify_zk verify_shared_multi_root_zk "
                         "verify_shared_multi_root lift_verify_multi_root"),
                        ("", "+is_classical@0 +is_classical@1 +is_classical@2 +is_classical@3 +is_classical@4"),
                        ("finish_classical_child", "+return"))),
}

# Retain the separate concrete targets, including the forwarding
# CanonicalPcs methods. The backend has two different lookup validators
# and two different WHIR weight closures.
LOOKUP["stackedAlgebra"] = LOOKUP["algebra"]
for key in ["lift", "plain", "liftChecks", "plainChecks"]:
    PCS[key + "OutsideFold"] = PCS[key]
for key in ["liftStep", "plainStep"]:
    ROUNDS[key + "OutsideFold"] = ROUNDS[key]
for key in ["plainEntry", "liftEntry"]:
    suffix = DISPATCH[key][0]
    DISPATCH[key + "Trait"] = (suffix, stages(suffix))
ZERO["checks"] = ("folded::verify_shared", stages(("packed_zero::verify check", "+return")))
ROOTS = {
    "direct": ("v16", "verify_v16_with_hash"),
    "batch": ("batch16", "verify_batch_v16_with_hash"),
    "prefix": ("v17", "verify_v17_with_hash"),
    "wired": ("wired", "verify_wired_v17_with_hash"),
}
SURFACE = {"call" + name.capitalize(): (name, stages(method))
           for name, (_, method) in ROOTS.items()}

READY = {"callReady" + name.capitalize():
         ("prepared_" + name, stages("verify_pq128_" + name)) for name in ROOTS}
READY.update({"serve" + name.capitalize():
              ("public_key::impl::verify_pq128_" + name,
               stages(method) if name == "direct" else stages("!pq128_gate_count", method))
              for name, (_, method) in ROOTS.items()})

PLANS = {"snarks": SNARKS, "lookup": LOOKUP, "zero": ZERO, "pcs": PCS, "dispatch": DISPATCH,
         "surface": SURFACE, "rounds": ROUNDS, "ready": READY}
