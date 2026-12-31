#!/usr/bin/env python3
"""Build the joint projected-code proofs and audit their trusted axioms."""
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PREFIX = "FormalProof4FHE.HasteBoots.Hayate"
MODULES = ["JointNativePrefix"]
NAMESPACE = PREFIX + "Switch.Joint."
THEOREMS = [
    "line_bound", "few_mixes", "heavy_size", "line_size", "clean_bound",
    "arithmetic", "points", "scales", "descent", "known_row", "recover",
    "success.encoded_all", "opening_bound", "protected_program", "random_setup",
    "linked_quantum", "quantum",
    "Directory.owner_bijective", "Directory.offset", "Directory.owner_tree",
    "Layout.combine_eq", "Layout.count_le", "Layout.observed", "Layout.committed",
    "Bound.unique", "Directory.bound_table", "Directory.unique", "Directory.checks_iff",
    "registered.unique", "header_eq", "flat_at", "flat_inj",
    "one_draw", "registered_quantum",
    "grove_read", "registered.restrict", "watched.capture", "capture",
    "retained_inner", "retained_selected", "retained_branch",
    "ReplayJoint.captures", "ReplayJoint.retained", "ReplayJoint.cleared", "ReplayJoint.identified",
    "ReplayJoint.recovered", "ReplayJoint.cheap", "ReplayJoint.detects", "ReplayJoint.measured",
    "ReplayJoint.supported", "ReplayJoint.pq", "ReplayJoint.pq_double",
    "Verifier.atPoint_finish", "Verifier.collapse_scalar", "Verifier.first_dense", "Verifier.first_observed",
    "Verifier.Packet.columns", "Verifier.Packet.transition_ok", "Verifier.Packet.opening", "Verifier.Packet.choice",
    "Verifier.charge", "Verifier.Opening.sound", "Verifier.Opening.accepted.or_charge", "Verifier.uncharged",
    "Verifier.measured_output", "Verifier.extraction", "Verifier.pq", "Verifier.pq_double",
    "Seed.key_input", "Seed.read_key", "Seed.explicit_rows", "Seed.implicit_rows",
    "Seed.result_eq", "Seed.unique", "Seed.parse_key", "Seed.explicit",
    "Seed.uniform", "Verifier.Sent.parsed", "Verifier.Opening.issued.parsed", "Verifier.apply_extractor",
    "Batch.candidates_bound", "Batch.bound", "Batch.bit_weights", "Batch.coefficient",
    "Batch.eval", "Batch.count", "Batch.light", "Batch.recover",
    "Batch.extract", "Batch.correct", "Batch.parent", "Batch.from_packet",
    "Batch.prefix_eq", "Batch.causal", "Batch.count_all", "Batch.recorded",
    "Circuit.fixed_encoding", "Circuit.native_tuple", "Circuit.native_pool", "Circuit.book_subset",
    "Circuit.public_rows", "Circuit.aliases", "Circuit.matrix", "Circuit.Lookup.authentic",
    "Circuit.Role.clean", "Circuit.Role.recover", "Circuit.Channel.extracted", "Circuit.Role.authenticated",
    "Circuit.Passed.witness", "Circuit.Fused.map", "Circuit.Fused.recover", "Circuit.Prefixed.map",
    "Circuit.Prefixed.recover", "Circuit.Switching.map", "Circuit.Switching.recover", "Circuit.finish",
    "Circuit.protocol16", "Circuit.protocol17", "Circuit.Single.plain", "Circuit.Single.Fused.map",
    "Circuit.Single.Fused.recover", "Circuit.Single.Prefixed.map", "Circuit.Single.Prefixed.recover", "Circuit.Single.Switching.map",
    "Circuit.Single.Switching.recover", "Circuit.Single.protocol16", "Circuit.Single.protocol17",
    "Experiment.update_pcs", "Experiment.update_outer", "Experiment.first_cheap", "Experiment.second_cheap",
    "Experiment.first_hit", "Experiment.second_hit", "Experiment.expand_loss", "Experiment.ordinary",
    "Experiment.doubled", "Experiment.searched", "Experiment.uncharged", "Experiment.no_mark",
    "Experiment.measured", "Experiment.on_support", "Experiment.transfer", "Experiment.measured_cache",
    "Experiment.extraction", "Experiment.pq", "Experiment.pq_double",
    "Circuit.Replay.verifies", "Circuit.Replay.current", "Circuit.Replay.sizes", "Circuit.Replay.fits",
    "Circuit.Replay.single", "Circuit.Replay.PacketAt.opened", "Circuit.Replay.Spec.restore", "Circuit.Replay.Judge.same",
    "Circuit.Replay.Judge.uninterrupted", "Circuit.Replay.Judge.recover_roles", "Circuit.Replay.Judge.canonical", "Circuit.Replay.Judge.secured",
    "Circuit.Replay.Judge.failure_le", "Circuit.Replay.Judge.fixed", "Circuit.Replay.Judge.sound", "Circuit.Replay.Judge.pq",
    "Circuit.Replay.Judge.pq128",
    "Circuit.Replay.Reversible.lifted", "Circuit.Replay.Reversible.fixed", "Circuit.Replay.Reversible.same", "Circuit.Replay.Reversible.sound",
    "Circuit.Replay.Reversible.pq128", "ByteOracle.projected", "ByteOracle.covers", "ByteOracle.no_draw",
    "ByteOracle.on_outer", "ByteOracle.on_hash", "ByteOracle.frame_ne", "ByteOracle.seed",
    "ByteOracle.issued", "ByteOracle.pq128", "ByteOracle.protocol16", "ByteOracle.protocol17",
    "ByteOracle.one16", "ByteOracle.one17",
    "ByteOracle.capacity", "ByteOracle.benchmarks", "logged.stored", "logged.present",
    "logged.bound", "Directory.query_count", "Directory.resolve.bound", "PublicRows.pinned",
    "PublicRows.registered", "PublicRows.from_sent", "Early.kept", "Early.Preview.determined",
    "Early.Preview.unique", "Early.Preview.few", "Early.Preview.retain", "Early.Preview.recover",
    "Early.Preview.reveal", "Early.Preview.entry", "Early.Preview.ready", "Early.Preview.group_anchor",
    "Early.Preview.cover", "Early.Preview.visible",
    "PublicRows.count", "PublicRows.original", "Circuit.Replay.loop_same", "Circuit.Replay.last_same",
    "Circuit.Replay.Invariant.same", "Circuit.Replay.Spec.run_same", "Circuit.Replay.Spec.fused_independent", "Circuit.Replay.Spec.prefixed_independent",
    "Circuit.Replay.Spec.switching_independent", "Circuit.Replay.Spec.single16_independent", "Circuit.Replay.Spec.single17_independent", "Circuit.Replay.Spec.singleSwitch_independent",
    "Circuit.Replay.Sheet.same_row", "Circuit.Replay.Sheet.located", "Circuit.Replay.Spec.Paper.replay", "Circuit.Replay.Spec.shows",
    "Journal.present", "Journal.restore", "Journal.Written.readback", "Early.Display.shows",
    "Early.Recorded.recover", "Circuit.Replay.Screen.earlier", "Circuit.Replay.Spec.Scanner.decoded", "Circuit.Replay.Spec.Scanner.current",
    "Circuit.Replay.Spec.Scanner.unique", "Circuit.Replay.Spec.Scanner.fresh", "Circuit.Replay.Spec.Scanner.displayed", "Circuit.Replay.PacketAt.depth",
    "Circuit.Replay.PacketAt.aligned", "Circuit.Replay.Spec.Scanner.admit",
    "Circuit.Replay.Recorder.recorded", "Circuit.Replay.Recorder.admit", "Circuit.Replay.Recorder.included", "Circuit.Replay.Recorder.reduction",
    "Circuit.Replay.Recorder.pq128",
    "ByteOracle.Xof.at_byte", "ByteOracle.Xof.digests", "ByteOracle.Xof.draws", "ByteOracle.Xof.circuit",
    "ByteOracle.Xof.uniform", "ByteOracle.Xof.disintegrate", "ByteOracle.Xof.simulate", "ByteOracle.Xof.condition",
    "ByteOracle.Xof.integrable", "ByteOracle.Xof.average", "ByteOracle.Xof.setup", "ByteOracle.Xof.upper_eq",
    "ByteOracle.Xof.pq128", "ByteOracle.Xof.reduce", "Circuit.Replay.PacketAt.issued", "Circuit.Replay.PacketAt.rows",
    "Circuit.Replay.Spec.Scanner.Registered.assembled", "Circuit.Replay.Spec.Scanner.Registered.registration", "Circuit.Replay.Spec.Scanner.Registered.visible", "Circuit.Replay.Spec.Scanner.Registered.traced",
    "ByteOracle.Xof.consistent", "ByteOracle.Xof.calls", "ByteOracle.Xof.feed", "ByteOracle.Xof.checked",
    "ByteOracle.Xof.included", "ByteOracle.Xof.envelope", "ByteOracle.Xof.sound", "ByteOracle.Xof.protocol16",
    "ByteOracle.Xof.protocol17", "ByteOracle.Xof.one16", "ByteOracle.Xof.one17",
    "Vectors.parse_iff", "Vectors.read_prefix", "Vectors.roundtrip", "Vectors.trailing",
    "Vectors.canonical", "Vectors.safe_mul", "Vectors.preflight_iff", "Vectors.order",
    "Vectors.base_order", "Vectors.answers", "Vectors.limb", "Vectors.combine_eq",
    "Vectors.at_position", "Vectors.sized", "Vectors.inspect_eq", "Vectors.parts",
    "Vectors.aligned", "Vectors.transition_eq", "Vectors.initial", "Vectors.run_eq",
    "Vectors.verifyAt_eq", "Vectors.verify_eq", "Vectors.accepts", "Vectors.Dimensions.serialized",
    "Vectors.Dimensions.assemble", "Vectors.Dimensions.sent", "Vectors.vector_size", "Vectors.Dimensions.table_count",
    "Vectors.Dimensions.size", "Vectors.Dimensions.frames",
    "Vectors.encoded_iff", "Vectors.check_iff", "Vectors.issue", "Vectors.accepted",
    "ByteOracle.Xof.Submitted.accepted_bytes", "ByteOracle.Xof.Submitted.included", "ByteOracle.Xof.Submitted.envelope", "ByteOracle.Xof.Submitted.sound",
    "ByteOracle.Xof.Submitted.protocol16", "ByteOracle.Xof.Submitted.protocol17", "ByteOracle.Xof.Submitted.one16", "ByteOracle.Xof.Submitted.one17",
    "Library.Code.path", "Library.Code.leads.trans", "Library.Code.leads.agree", "Library.Code.guard.trans",
    "Library.Code.guard.agree", "Library.Code.comparison", "Library.Code.sends.agree_iff", "Library.JointVM.setup",
    "Library.JointVM.width", "Library.JointVM.guard_mul", "Library.JointVM.headers", "Library.JointVM.scan_start",
    "Library.JointVM.scan_one", "Library.JointVM.scan_body", "Library.JointVM.scan_all", "Library.JointVM.checked",
    "Library.JointVM.reading", "Library.JointVM.writing",
    "Library.Code.pending", "Library.Code.direct_ok", "Library.Code.call", "Library.JointVM.transcript",
    "Library.JointVM.points", "Library.JointVM.answers", "Library.JointVM.draw", "Library.JointVM.value",
    "Library.JointVM.residual", "Library.JointVM.launch", "Library.JointVM.next", "Library.JointVM.choose",
    "Library.JointVM.have_child", "Library.JointVM.no_child", "Library.JointVM.root_load", "Library.JointVM.borrow_root",
    "Library.JointVM.bind_root", "Library.JointVM.next_points", "Library.JointVM.extension_load", "Library.JointVM.child_answers",
    "Library.JointVM.enter_child", "Library.JointVM.final_table", "Library.JointVM.enter_last", "Library.JointVM.pick",
    "Library.JointVM.first", "Library.JointVM.groups", "Library.JointVM.denied", "Library.JointVM.combine",
    "Library.JointVM.no_values", "Library.JointVM.got_values", "Library.JointVM.make_claims", "Library.JointVM.sub_one",
    "Library.JointVM.later_round", "Library.JointVM.later_root", "Library.JointVM.authenticate", "Library.JointVM.wrong_root",
    "Library.JointVM.opening", "Library.JointVM.short_opening", "Library.JointVM.observed", "Library.JointVM.values",
    "Library.JointVM.batch", "Library.JointVM.update", "Library.JointVM.start_polys", "Library.JointVM.fetch_poly",
    "Library.JointVM.end_polys", "Library.JointVM.poly_fields", "Library.JointVM.poly_draw", "Library.JointVM.poly_get",
    "Library.JointVM.poly_next", "Library.JointVM.poly_push", "Library.JointVM.fold", "Library.JointVM.expand",
    "Library.JointVM.go", "Library.JointVM.finish_point", "Library.JointVM.final_dot", "Library.JointVM.final_ne",
    "Library.JointVM.false_claim", "Library.JointVM.points_start", "Library.JointVM.take_point", "Library.JointVM.end_points",
    "Library.JointVM.point_expand", "Library.JointVM.point_dot", "Library.JointVM.point_ne", "Library.JointVM.wrong_point",
    "Library.JointVM.point_loop", "Library.JointVM.coordinates", "Library.JointVM.final_return",
    "Library.Release.tables", "Library.Release.one", "Library.Release.all", "Library.Release.shape_iff",
    "Library.Release.entry", "Library.Release.valid", "Library.Release.Valid.length", "Library.Release.start_eq",
    "Library.Release.positive", "Library.Release.trace_eq", "Library.Release.pairs", "Library.Release.item",
    "Library.Release.parallel_eq", "Library.Release.record_eq", "Library.Release.Accumulate.get_eq", "Library.Release.Accumulate.selected",
    "Library.Release.Accumulate.score_eq", "Library.Release.Accumulate.empty", "Library.Release.Accumulate.add", "Library.Release.Accumulate.all",
    "Library.Release.Accumulate.vec_eq", "Library.Release.Accumulate.ordered", "Library.Release.Accumulate.replace", "Library.Release.Accumulate.store",
    "Library.Release.Accumulate.iterate", "Library.Release.Accumulate.at_cell", "Library.Release.Accumulate.write_cell", "Library.Release.Accumulate.cells",
    "Library.Release.Accumulate.start_zip", "Library.Release.Accumulate.full", "Library.Release.Accumulate.cleanup", "Library.Release.Accumulate.added",
    "Library.Release.Accumulate.begin_outer", "Library.Release.Accumulate.next", "Library.Release.Accumulate.pick", "Library.Release.Accumulate.group_row",
    "Library.Release.Accumulate.one", "Library.Release.Accumulate.through", "Library.Code.unique", "Library.Code.normal_iff",
    "Library.Code.reached", "Library.Release.Accumulate.exit", "Library.Release.Accumulate.run", "Library.Release.Accumulate.authenticated",
    "Library.Release.leads", "Library.Release.reject", "Library.Release.denied", "Library.Release.sampled",
    "Library.Release.wrap_eq", "Library.Release.field", "Library.Release.bind", "Library.Release.weigh",
    "Library.Release.one_point", "Library.Release.points_through", "Library.Release.check_points", "Library.Release.coordinates",
    "Library.Release.terminal",
    "Library.Release.wrap_offer", "Library.Release.one_poly", "Library.Release.all_polys", "Library.Release.run_polys",
    "Library.Release.shrink", "Library.Release.batch_draw", "Library.Release.reduce_claims", "Library.Release.proceed",
    "Library.Release.observations", "Library.Release.inspect", "Library.Release.assemble_head", "Library.Release.combined",
    "Library.Release.inspect_head", "Library.Release.point_offer", "Library.Release.index_offer", "Library.Release.pick",
    "Library.Release.last_table", "Library.Release.borrow", "Library.Release.child_entry",
    "Library.Release.Tail.here", "Library.Release.Tail.key", "Library.Release.Tail.more", "Library.Release.whole",
    "Library.Release.Tail.split", "Library.Release.Valid.counts", "Library.Release.Follows.here", "Library.Release.Follows.channel_eq",
    "Library.Release.end_route", "Library.Release.step_route", "Library.Release.loop", "Library.Release.transition",
    "Library.Release.draw_head", "Library.Release.initial_value", "Library.Release.launch", "Library.Release.run",
    "Library.Release.verifyAt", "Library.Release.key_route", "Library.Release.main_route", "Library.Release.verifier",
    "Library.Release.runs_iff", "Library.Release.success",
    "Library.Release.Lane.worker", "Library.Release.Lane.parallel_eq", "Library.Release.Lane.evaluate_eq", "Library.Release.encoded_iff",
    "Library.Release.encoded_done", "ByteOracle.Xof.Executed.run_iff", "ByteOracle.Xof.Executed.same", "ByteOracle.Xof.Executed.sound",
    "ByteOracle.Xof.Executed.protocol16", "ByteOracle.Xof.Executed.protocol17", "ByteOracle.Xof.Executed.one16", "ByteOracle.Xof.Executed.one17",
    "Library.Deferred.add_eq", "Library.Deferred.total_eq", "Library.Deferred.count_eq", "Library.Deferred.slice_eq",
    "Library.Deferred.split_eq", "Library.Deferred.opened_eq", "Library.Deferred.unavailable", "Library.Deferred.failure",
    "Library.Deferred.fail_before", "Library.Deferred.sends.pass", "Library.Deferred.sends.stop", "Library.Deferred.guard.trans",
    "Library.Deferred.reading", "Library.Deferred.writing", "Library.Deferred.begin_call", "Library.Deferred.err",
    "Library.Deferred.begin_err", "Library.Deferred.prepared", "Library.Deferred.whir", "Library.Deferred.summed",
    "Library.Deferred.guard_false", "Library.Deferred.rounds", "Library.Deferred.matched", "Library.Deferred.same_total",
    "Library.Deferred.targets", "Library.Deferred.dimensions", "Library.Deferred.resolve", "Library.Deferred.resolve_err",
    "Library.Deferred.resolved",
    "Library.Deferred.Ready.restore", "Library.Deferred.mismatch_plain", "Library.Deferred.mismatch_lift", "Library.Deferred.no_physical",
    "Library.Deferred.literal", "Library.Deferred.check_plain", "Library.Deferred.check_lift", "Library.Deferred.plain_gamma",
    "Library.Deferred.plain_rho", "Library.Deferred.plain_statement", "Library.Deferred.plain_enter", "Library.Deferred.low_eq",
    "Library.Deferred.physical_rows", "Library.Deferred.physical_err", "Library.Deferred.lifted_rows", "Library.Deferred.lift_gamma",
    "Library.Deferred.lift_rho", "Library.Deferred.lift_statement", "Library.Deferred.lift_enter", "Library.Deferred.verify_point",
    "Library.Deferred.sparse_weights", "Library.Deferred.weights_err", "Library.Deferred.weights_ok", "Library.Deferred.plain_weights",
    "Library.Deferred.lift_weights", "Library.Deferred.map_targets", "Library.Deferred.plain_terminal", "Library.Deferred.lift_terminal",
    "Library.Deferred.plain_end", "Library.Deferred.lift_end", "Library.Deferred.compare", "Library.Deferred.wrong_sum",
    "Library.Deferred.equal_sum", "Library.Deferred.Ready.restore_objects", "Library.Deferred.seed", "Library.Deferred.make_claim",
    "Library.Deferred.verify", "Library.Deferred.rejected", "Library.Deferred.finish", "Library.Deferred.finish_err",
    "Library.Deferred.finish_ok",
    "NativeBatch.canonical", "NativeBatch.canonical_value", "NativeBatch.polynomial_order", "NativeBatch.targets_order",
    "NativeBatch.step_eq", "NativeBatch.fold_run", "NativeBatch.point_length", "NativeBatch.dimension_fit",
    "NativeBatch.raw_eq", "NativeBatch.chain", "NativeBatch.weight_eq", "NativeBatch.row_eq",
    "NativeBatch.terminal_eq", "NativeBatch.initial_eq", "NativeBatch.table_order", "NativeBatch.first_eq",
    "NativeBatch.last_eq", "NativeBatch.test_iff", "NativeBatch.point_eq", "NativeBatch.advance",
    "NativeBatch.segment_order", "NativeBatch.ofFn_get", "NativeBatch.row_slice", "NativeBatch.global_slice",
    "NativeBatch.total_rows",
    "NativeBatch.reply_eq", "NativeBatch.answers", "NativeBatch.raw_answers", "NativeBatch.fields_same",
    "NativeBatch.draw_frames", "NativeBatch.received", "NativeBatch.tracks.write", "NativeBatch.tracks.other",
    "NativeBatch.keeps", "NativeBatch.empty_read", "NativeBatch.tracks.identified", "NativeBatch.announced",
    "NativeBatch.tracks.optional", "NativeBatch.current", "NativeBatch.layouts", "NativeBatch.transforms",
    "NativeBatch.rows", "NativeBatch.fresh", "NativeBatch.Path.length", "NativeBatch.Path.gamma_call",
    "NativeBatch.Path.rho_call", "NativeBatch.Path.variable_call", "NativeBatch.Path.point_bytes", "NativeBatch.Path.gamma_eq",
    "NativeBatch.Path.rho_eq", "NativeBatch.Path.gamma_fit", "NativeBatch.Path.rho_fit", "NativeBatch.Path.through_rho",
    "NativeBatch.Path.reached", "NativeBatch.Path.draw_plan", "NativeBatch.Path.clean_post", "NativeBatch.Path.variable_prefix",
    "NativeBatch.Path.polynomial_prefix", "NativeBatch.Path.parent_messages", "NativeBatch.Path.claim_read", "NativeBatch.Path.child_messages",
    "NativeBatch.Path.ntt_read", "NativeBatch.Path.row_read", "NativeBatch.Path.map_read", "NativeBatch.Path.source_read",
    "NativeBatch.Path.entry_read", "NativeBatch.Path.prefix_read",
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    modules = [PREFIX + name for name in MODULES]
    subprocess.run(["lake", "build", *modules], check=True, cwd=ROOT)
    source = ["import " + module for module in modules]
    source.extend("#print axioms " + NAMESPACE + name for name in THEOREMS)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "JointAudit.lean"
        path.write_text("\n".join(source) + "\n")
        result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                stdout=subprocess.PIPE, text=True)
        if result.returncode:
            print(result.stdout)
            result.check_returncode()
    for name in THEOREMS:
        full = re.escape(NAMESPACE + name)
        match = re.search(rf"'{full}' depends on axioms:\s*\[(.*?)\]", result.stdout, re.S)
        if not match:
            if re.search(rf"'{full}' does not depend on any axioms", result.stdout):
                continue
            raise ValueError(f"Missing axiom report for {name}\n{result.stdout}")
        extra = {item.strip() for item in match[1].split(",")} - ALLOWED
        if extra:
            raise ValueError(f"Unexpected axioms for {name} {extra}")
    print(f"Checked the axiom sets of {len(THEOREMS)} joint opening theorems.")


if __name__ == "__main__":
    main()
