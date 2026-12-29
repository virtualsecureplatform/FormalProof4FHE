module
public import FormalProof4FHE.HasteBoots.HayateRustIdentity
public import FormalProof4FHE.HasteBoots.HayateRustModelChange

@[expose] public section
/-!
# Separation of the external operations from all named verifier bodies
-/
namespace FormalProof4FHE.HasteBoots.HayateRustImports

open HayateRustCalls HayateRustRun HayateRustSource HayateRustIdentity
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

set_option maxHeartbeats 600000000
/-- The release calls that may be implemented by an external operation.
    Rust methods carried as basic blocks have distinct names. -/
def foreignNames : List String :=
  ["algebra::goldilocks::impl::eq",
   "core::cmp::PartialEq::ne",
   "core::cmp::PartialEq::ne<GoldilocksExtension6>",
   "core::cmp::impls::impl::ne",
   "core::slice::impl::len",
   "digest::digest::impl::digest",
   "helper::transcript::impl::append_message",
   "helper::transcript::impl::finish_classical_child",
   "helper::transcript::impl::fork_classical_extension",
   "helper::transcript::impl::get_challenge",
   "helper::transcript::impl::get_challenge_bytes",
   "helper::transcript::impl::get_vec_challenge",
   "helper::transcript::impl::is_classical",
   "helper::transcript::impl::new_classical",
   "helper::transcript::impl::new_classical_atomic_columns",
   "helper::transcript::impl::new_classical_atomic_ntt",
   "helper::transcript::impl::new_classical_atomic_phases",
   "helper::transcript::impl::new_classical_atomic_zerocheck",
   "helper::transcript::impl::new_direct_extension",
   "mir::dimension",
   "mir::empty_trailer",
   "mir::return",
   "mir::version",
   "pcs::classical_profile::impl::profile",
   "pcs::classical_profile::impl::validate_field",
   "pcs::matrix_weighted::backend::CanonicalPcs::validate_values",
   "pcs::matrix_weighted::whir::batchfold::final_cube",
   "pcs::matrix_weighted::whir::batchfold::plain_statement",
   "pcs::matrix_weighted::whir::batchfold::sparse_terminal",
   "pcs::matrix_weighted::whir::batchfold::statement",
   "pcs::matrix_weighted::whir::batchfold::verify_opening_sizes",
   "pcs::matrix_weighted::whir::deferred::commitments",
   "pcs::matrix_weighted::whir::deferred::index_sets",
   "pcs::matrix_weighted::whir::deferred::physical_rows",
   "pcs::matrix_weighted::whir::deferred::registered_values",
   "pcs::matrix_weighted::whir::deferred::transforms",
   "pcs::matrix_weighted::whir::deferred_lift_layouts",
   "pcs::matrix_weighted::whir::impl::canonical_stage_queries",
   "pcs::matrix_weighted::whir::impl::deferred_witness_group",
   "pcs::matrix_weighted::whir::map_queries",
   "pcs::utils::hash::Hash::new",
   "pcs::utils::hash::Hash::new<Blake3Hash>",
   "pcs::utils::hash::impl::output_reset",
   "pcs::utils::hash::impl::output_reset<Blake3Hash>",
   "pcs::utils::hash::impl::update_hash_value",
   "pcs::utils::hash::impl::update_hash_value<Blake3Hash>",
   "pcs::whir::lift_claim",
   "pcs::whir::lift_row_layout",
   "pcs::whir::ranked_queries",
   "pcs::whir::resolve_lift_groups",
   "pcs::whir::shared_claim",
   "pcs::whir::verify_batch_tail_eval",
   "pcs::whir::whir_final_cosets",
   "pcs::whir::whir_lift_total",
   "pcs::whir::whir_next",
   "pcs::whir::whir_plain_total",
   "pcs::whir::whir_replies",
   "pcs::whir::whir_shift",
   "pcs::whir::whir_start",
   "rayon::iter::ParallelIterator::try_for_each",
   "snarks::packed_accumulator::accepted_cmux",
   "snarks::packed_accumulator::cmux_public",
   "snarks::packed_accumulator::impl::new",
   "snarks::packed_decomposition::canonical::gkr::is_goldilocks_radix8",
   "snarks::packed_decomposition::canonical::gkr::projection::matches",
   "snarks::packed_decomposition::canonical::gkr::projection::split_point",
   "snarks::packed_decomposition::canonical::gkr::registry::digit_oracles",
   "snarks::packed_decomposition::canonical::gkr::registry::ordered_sources",
   "snarks::packed_decomposition::canonical::gkr::registry::virtual_requests",
   "snarks::packed_decomposition::canonical::gkr::virtual_borrow_count",
   "snarks::packed_decomposition::impl::new",
   "snarks::packed_decomposition::impl::num_digits",
   "snarks::packed_decomposition::impl::radix",
   "snarks::packed_extension::scalar_query",
   "snarks::packed_extension_lookup::canonical::mult_gkr::canonical_requests",
   "snarks::packed_extension_lookup::canonical::mult_gkr::impl::validate_values",
   "snarks::packed_extension_lookup::canonical::mult_gkr::selected_claims",
   "snarks::packed_extension_lookup::canonical::mult_gkr::stacked_oracles",
   "snarks::packed_extension_lookup::canonical::mult_gkr::used_slots",
   "snarks::packed_extension_lookup::canonical::mult_gkr::verifier::correct_totals",
   "snarks::packed_extension_lookup::canonical::mult_gkr::verifier::project_terminal",
   "snarks::packed_extension_lookup::canonical::mult_gkr::verifier::terminal",
   "snarks::packed_key_switch::canonical::protocol::build_role2_virtual_stage_claims",
   "snarks::packed_key_switch::canonical::protocol::checked::all_known",
   "snarks::packed_key_switch::canonical::protocol::checked::batch",
   "snarks::packed_key_switch::canonical::protocol::checked::endpoint",
   "snarks::packed_key_switch::canonical::protocol::checked::factors",
   "snarks::packed_key_switch::canonical::protocol::checked::known",
   "snarks::packed_key_switch::canonical::protocol::key_inputs",
   "snarks::packed_key_switch::canonical::protocol::key_outputs",
   "snarks::packed_key_switch::canonical::protocol::query_values",
   "snarks::packed_key_switch::extraction_shape_dimensions",
   "snarks::packed_key_switch::impl::decomposition",
   "snarks::packed_key_switch::impl::digits",
   "snarks::packed_key_switch::product_shape_dimensions",
   "snarks::packed_monomial::canonical::fused_terminal",
   "snarks::packed_monomial::canonical::prefix::checked_groups",
   "snarks::packed_monomial::canonical::prefix::terminal",
   "snarks::packed_monomial::product_shape",
   "snarks::packed_oracle::key_columns",
   "snarks::packed_pbs::canonical::build_role0_virtual_stage_claims",
   "snarks::packed_pbs::canonical::classical::parameters",
   "snarks::packed_pbs::canonical::classical::public_key::pq128_gate_count",
   "snarks::packed_pbs::canonical::classical::wiring::validate_and_resolve_wired_statements",
   "snarks::packed_pbs::canonical::handoff::batch_outputs",
   "snarks::packed_pbs::canonical::handoff::collect_statements",
   "snarks::packed_pbs::canonical::handoff::prefix_outputs",
   "snarks::packed_pbs::canonical::impl::borrowed",
   "snarks::packed_pbs::canonical::nand::nand_statements",
   "snarks::packed_pbs::canonical::prefix_checks::final_answers",
   "snarks::packed_pbs::canonical::prefix_checks::stages",
   "snarks::packed_pbs::canonical::prefix_inputs",
   "snarks::packed_pbs::canonical::rotation_tail",
   "snarks::packed_pbs::canonical::shape",
   "snarks::packed_pbs::canonical::statement",
   "snarks::packed_pbs::canonical::usize_to_field_pbs",
   "snarks::packed_pbs::impl::decomposition",
   "snarks::packed_pbs::public_inputs",
   "snarks::packed_relation::canonical_shape",
   "snarks::packed_relation::single_claim",
   "snarks::virtual_schedule::assemble",
   "snarks::virtual_schedule::batch_roots",
   "snarks::virtual_schedule::checked",
   "snarks::virtual_schedule::direct_roots",
   "sumcheck::packed::challenge_pair",
   "sumcheck::packed::impl::validate",
   "sumcheck::packed::proof_dimensions",
   "sumcheck::packed::round_values",
   "sumcheck::packed_zero::check_first",
   "sumcheck::packed_zero::evaluate_public_equality",
   "sumcheck::packed_zero::impl::check"]

def leafOnly (name : String) :=
  ["helper::transcript::impl::append_message",
   "helper::transcript::impl::finish_classical_child",
   "helper::transcript::impl::fork_classical_extension",
   "helper::transcript::impl::get_challenge",
   "helper::transcript::impl::get_challenge_bytes",
   "helper::transcript::impl::get_vec_challenge",
   "helper::transcript::impl::is_classical",
   "helper::transcript::impl::new_classical",
   "helper::transcript::impl::new_classical_atomic_columns",
   "helper::transcript::impl::new_classical_atomic_ntt",
   "helper::transcript::impl::new_classical_atomic_phases",
   "helper::transcript::impl::new_classical_atomic_zerocheck",
   "helper::transcript::impl::new_direct_extension",
   "pcs::utils::hash::Hash::new","pcs::utils::hash::impl::update_hash_value",
   "pcs::utils::hash::impl::output_reset","pcs::whir::ranked_queries",
   "pcs::whir::resolve_lift_groups","pcs::whir::lift_row_layout",
   "snarks::virtual_schedule::checked"].contains name

theorem separate :
    names.all (fun n => !foreignNames.contains n && !leafOnly n) = true :=
  by decide +kernel
def covered : Target → Bool
  | .body _ => true
  | .foreign n => foreignNames.contains n

def inspected (body : Body) (n : Nat) : Bool := covered (body.sites n).target

def safe (body : Body) (ps : HayateRustFlow.Plan) :=
  ps.all fun st => st.loop.all (inspected body) && st.must.all (inspected body)

theorem checked : ∀ i : Fin HayateRustSource.count,
    safe (library i.val) (library i.val).plan = true := by decide +kernel
end
end FormalProof4FHE.HasteBoots.HayateRustImports
