module
public import FormalProof4FHE.HasteBoots.HayateRustSource.Support

@[expose] public section
/-!
# Call graph closure for local computations in the release verifier
-/
namespace FormalProof4FHE.HasteBoots.HayateRustSupportGraph

open HayateRustSource.Support
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j : Nat} {d : Node}
/-- The release transcript and digest interfaces, including the
    constructors and alternate digest on other configuration branches. -/
def reserved : List String :=
  ["helper::transcript::impl::new_classical_atomic_columns",
   "helper::transcript::impl::is_classical",
   "helper::transcript::impl::append_message",
   "helper::transcript::impl::get_challenge_bytes",
   "helper::transcript::impl::get_challenge",
   "helper::transcript::impl::get_vec_challenge",
   "helper::transcript::impl::fork_classical_extension",
   "helper::transcript::impl::finish_classical_child",
   "pcs::utils::hash::Hash::new",
   "pcs::utils::hash::impl::update_hash_value",
   "pcs::utils::hash::impl::output_reset",
   "helper::transcript::impl::new_classical",
   "helper::transcript::impl::new_classical_atomic_ntt",
   "helper::transcript::impl::new_classical_atomic_phases",
   "helper::transcript::impl::new_classical_atomic_zerocheck",
   "helper::transcript::impl::new_direct_extension",
   "digest::digest::impl::digest"]

/-- The imports needed by local helpers, with their numbers of concrete
    declarations. The fixed byte encoder is listed as one import.
    This list is kept separately from the regenerated graph. -/
def imports : List (String × Nat) :=
  [("core::result::impl::branch",186),
   ("core::result::impl::expect",3),
   ("core::result::impl::from_residual",119),
   ("core::result::impl::map",7),
   ("core::result::impl::map_err",127),
   ("core::result::impl::ok",1),
   ("algebra::extension::AbstractExtensionField::monomial",1),
   ("algebra::extension::binomial_extension::impl::add",1),
   ("algebra::extension::binomial_extension::impl::add_assign",1),
   ("algebra::extension::binomial_extension::impl::as_base_slice",1),
   ("algebra::extension::binomial_extension::impl::div",1),
   ("algebra::extension::binomial_extension::impl::eq",1),
   ("algebra::extension::binomial_extension::impl::from_base",1),
   ("algebra::extension::binomial_extension::impl::from_base_slice",1),
   ("algebra::extension::binomial_extension::impl::inv",1),
   ("algebra::extension::binomial_extension::impl::is_zero",1),
   ("algebra::extension::binomial_extension::impl::mul",2),
   ("algebra::extension::binomial_extension::impl::mul_assign",1),
   ("algebra::extension::binomial_extension::impl::one",1),
   ("algebra::extension::binomial_extension::impl::sub",1),
   ("algebra::extension::binomial_extension::impl::sub_assign",1),
   ("algebra::extension::binomial_extension::impl::with_base_component",1),
   ("algebra::extension::binomial_extension::impl::zero",1),
   ("algebra::goldilocks::goldilocks_ntt::impl::from",1),
   ("algebra::goldilocks::goldilocks_ntt::impl::generate_ntt_table",1),
   ("algebra::goldilocks::goldilocks_ntt::impl::get_ntt_root",1),
   ("algebra::goldilocks::goldilocks_ntt::impl::get_ntt_table",1),
   ("algebra::goldilocks::goldilocks_ntt::impl::init_ntt_table",1),
   ("algebra::goldilocks::impl::FIXED_LE_BYTES",1),
   ("algebra::goldilocks::impl::add",1),
   ("algebra::goldilocks::impl::add_assign",1),
   ("algebra::goldilocks::impl::canonicalized",1),
   ("algebra::goldilocks::impl::div",1),
   ("algebra::goldilocks::impl::eq",1),
   ("algebra::goldilocks::impl::is_zero",1),
   ("algebra::goldilocks::impl::mul",1),
   ("algebra::goldilocks::impl::mul_assign",1),
   ("algebra::goldilocks::impl::neg",1),
   ("algebra::goldilocks::impl::new",1),
   ("algebra::goldilocks::impl::one",1),
   ("algebra::goldilocks::impl::sub",1),
   ("algebra::goldilocks::impl::sub_assign",1),
   ("algebra::goldilocks::impl::value",1),
   ("algebra::goldilocks::impl::zero",1),
   ("algebra::matrix_weighted::canonical_entries",1),
   ("algebra::matrix_weighted::impl::apply",1),
   ("algebra::matrix_weighted::impl::canonical_pair",1),
   ("algebra::matrix_weighted::impl::clone",2),
   ("algebra::matrix_weighted::impl::combine",1),
   ("algebra::matrix_weighted::impl::diagonal",1),
   ("algebra::matrix_weighted::impl::evaluate_slice",1),
   ("algebra::matrix_weighted::impl::identity",1),
   ("algebra::matrix_weighted::impl::mul",1),
   ("algebra::matrix_weighted::impl::mul_vector",1),
   ("algebra::matrix_weighted::impl::new",2),
   ("algebra::matrix_weighted::impl::num_vars",1),
   ("algebra::matrix_weighted::impl::validate",1),
   ("algebra::matrix_weighted::impl::values",2),
   ("algebra::matrix_weighted::impl::width",1),
   ("algebra::modulus_switching::round_modulus_u128",1),
   ("algebra::primitive::impl::as_into",1),
   ("algebra::transformation::concrete::prime64::impl::inverse_transform_slice",1),
   ("algebra::transformation::concrete::prime64::impl::root",1),
   ("algebra::transformation::concrete::prime64::impl::transform_slice",1),
   ("alloc::borrow::impl::deref",1),
   ("alloc::boxed::box_assume_init_into_vec_unsafe",11),
   ("alloc::boxed::impl::new_uninit",11),
   ("alloc::fmt::format",1),
   ("alloc::slice::impl::to_vec",4),
   ("alloc::string::impl::deref",1),
   ("alloc::string::impl::eq",1),
   ("alloc::string::impl::to_string",16),
   ("alloc::sync::impl::deref",1),
   ("alloc::vec::from_elem",9),
   ("alloc::vec::impl::as_ref",1),
   ("alloc::vec::impl::as_slice",6),
   ("alloc::vec::impl::clear",1),
   ("alloc::vec::impl::clone",7),
   ("alloc::vec::impl::deref",49),
   ("alloc::vec::impl::deref_mut",6),
   ("alloc::vec::impl::extend",10),
   ("alloc::vec::impl::extend_from_slice",4),
   ("alloc::vec::impl::index",40),
   ("alloc::vec::impl::index_mut",10),
   ("alloc::vec::impl::into_iter",17),
   ("alloc::vec::impl::is_empty",5),
   ("alloc::vec::impl::len",40),
   ("alloc::vec::impl::new",9),
   ("alloc::vec::impl::push",40),
   ("alloc::vec::impl::reserve",2),
   ("alloc::vec::impl::truncate",1),
   ("alloc::vec::impl::with_capacity",39),
   ("alloc::vec::into_iter::impl::next",6),
   ("alloc::vec::partial_eq::impl::ne",1),
   ("bincode::config::impl::with_fixed_int_encoding",1),
   ("bincode::config::standard",1),
   ("bincode::features::serde::ser::encode_into_slice",8),
   ("bincode::features::serde::ser::encode_to_vec",11),
   ("core::array::equality::impl::eq",1),
   ("core::array::impl::as_slice",6),
   ("core::array::impl::index",1),
   ("core::array::impl::into_iter",1),
   ("core::array::iter::impl::into_iter",6),
   ("core::array::iter::impl::next",5),
   ("core::clone::impls::impl::clone",1),
   ("core::cmp::Ord::max",2),
   ("core::cmp::Ord::min",1),
   ("core::cmp::PartialEq::ne",5),
   ("core::cmp::impls::impl::clamp",1),
   ("core::cmp::impls::impl::eq",1),
   ("core::cmp::impls::impl::ne",1),
   ("core::convert::impl::into",2),
   ("core::convert::impl::try_into",1),
   ("core::convert::num::impl::from",1),
   ("core::convert::num::ptr_try_from_impls::impl::try_from",2),
   ("core::fmt::impl::new",1),
   ("core::fmt::rt::impl::new_display",2),
   ("core::hint::must_use",1),
   ("core::iter::adapters::chain::impl::next",3),
   ("core::iter::adapters::enumerate::impl::next",14),
   ("core::iter::adapters::rev::impl::next",3),
   ("core::iter::adapters::step_by::impl::next",1),
   ("core::iter::adapters::zip::impl::next",9),
   ("core::iter::range::impl::next",1),
   ("core::iter::sources::once::once",1),
   ("core::iter::traits::collect::impl::into_iter",31),
   ("core::iter::traits::iterator::Iterator::any",4),
   ("core::iter::traits::iterator::Iterator::chain",6),
   ("core::iter::traits::iterator::Iterator::collect",33),
   ("core::iter::traits::iterator::Iterator::copied",1),
   ("core::iter::traits::iterator::Iterator::count",1),
   ("core::iter::traits::iterator::Iterator::enumerate",14),
   ("core::iter::traits::iterator::Iterator::flat_map",3),
   ("core::iter::traits::iterator::Iterator::flatten",1),
   ("core::iter::traits::iterator::Iterator::for_each",1),
   ("core::iter::traits::iterator::Iterator::map",44),
   ("core::iter::traits::iterator::Iterator::rev",3),
   ("core::iter::traits::iterator::Iterator::step_by",1),
   ("core::iter::traits::iterator::Iterator::sum",5),
   ("core::iter::traits::iterator::Iterator::take_while",1),
   ("core::iter::traits::iterator::Iterator::try_for_each",1),
   ("core::iter::traits::iterator::Iterator::zip",17),
   ("core::mem::size_of",3),
   ("core::mem::swap",1),
   ("core::num::impl::checked_add",1),
   ("core::num::impl::checked_ilog2",1),
   ("core::num::impl::checked_mul",1),
   ("core::num::impl::checked_next_power_of_two",1),
   ("core::num::impl::checked_shl",1),
   ("core::num::impl::checked_sub",1),
   ("core::num::impl::div_ceil",1),
   ("core::num::impl::from_le_bytes",1),
   ("core::num::impl::ilog2",1),
   ("core::num::impl::is_power_of_two",1),
   ("core::num::impl::leading_zeros",2),
   ("core::num::impl::next_power_of_two",1),
   ("core::num::impl::reverse_bits",1),
   ("core::num::impl::saturating_sub",1),
   ("core::num::impl::to_le_bytes",2),
   ("core::ops::bit::impl::shr",1),
   ("core::ops::range::impl::new",1),
   ("core::option::Option::Some",1),
   ("core::option::impl::and_then",6),
   ("core::option::impl::as_ref",3),
   ("core::option::impl::copied",1),
   ("core::option::impl::eq",1),
   ("core::option::impl::expect",2),
   ("core::option::impl::is_none",4),
   ("core::option::impl::is_some",7),
   ("core::option::impl::map",2),
   ("core::option::impl::map_or",4),
   ("core::option::impl::ok_or",7),
   ("core::option::impl::ok_or_else",23),
   ("core::option::impl::unwrap",1),
   ("core::option::impl::unwrap_or_else",3),
   ("core::slice::impl::chunks_exact",1),
   ("core::slice::impl::chunks_exact_mut",1),
   ("core::slice::impl::copy_from_slice",2),
   ("core::slice::impl::fill",1),
   ("core::slice::impl::first",3),
   ("core::slice::impl::get",2),
   ("core::slice::impl::is_empty",14),
   ("core::slice::impl::iter",26),
   ("core::slice::impl::iter_mut",1),
   ("core::slice::impl::last_mut",1),
   ("core::slice::impl::len",42),
   ("core::slice::impl::sort_unstable",2),
   ("core::slice::impl::split_at",1),
   ("core::slice::impl::split_at_mut",1),
   ("core::slice::index::impl::index",8),
   ("core::slice::index::impl::index_mut",1),
   ("core::slice::iter::impl::any",49),
   ("core::slice::iter::impl::fold",1),
   ("core::slice::iter::impl::into_iter",14),
   ("core::slice::iter::impl::next",20),
   ("core::str::impl::parse",1),
   ("core::str::traits::impl::eq",1),
   ("merlin::transcript::impl::new",1),
   ("rayon::iter::IndexedParallelIterator::enumerate",3),
   ("rayon::iter::IndexedParallelIterator::zip",1),
   ("rayon::iter::ParallelIterator::collect",18),
   ("rayon::iter::ParallelIterator::for_each",4),
   ("rayon::iter::ParallelIterator::map",18),
   ("rayon::iter::ParallelIterator::try_for_each",1),
   ("rayon::iter::impl::par_iter",3),
   ("rayon::iter::impl::par_iter_mut",1),
   ("rayon::range::impl::into_par_iter",1),
   ("rayon::slice::ParallelSlice::par_chunks_exact",1),
   ("rayon::slice::ParallelSliceMut::par_chunks_exact_mut",1),
   ("std::collections::hash::set::impl::len",1),
   ("algebra::error::AlgebraError::impl::drop_glue",1),
   ("algebra::goldilocks::Goldilocks::impl::drop_glue",1),
   ("algebra::matrix_weighted::BroadcastQuery::impl::drop_glue",1),
   ("algebra::matrix_weighted::Matrix::impl::drop_glue",1),
   ("algebra::matrix_weighted::MatrixPair::impl::drop_glue",1),
   ("algebra::matrix_weighted::PackedTable::impl::drop_glue",1),
   ("algebra::matrix_weighted::ShapeError::impl::drop_glue",1),
   ("algebra::transformation::concrete::prime64::ConcreteTable::impl::drop_glue",1),
   ("alloc::borrow::Cow::impl::drop_glue",1),
   ("alloc::boxed::Box::impl::drop_glue",4),
   ("alloc::string::String::impl::drop_glue",1),
   ("alloc::sync::Arc::impl::drop_glue",1),
   ("alloc::vec::Vec::impl::drop_glue",46),
   ("alloc::vec::into_iter::IntoIter::impl::drop_glue",7),
   ("blake3::Hasher::impl::drop_glue",1),
   ("core::array::iter::IntoIter::impl::drop_glue",5),
   ("core::iter::adapters::chain::Chain::impl::drop_glue",1),
   ("core::iter::adapters::enumerate::Enumerate::impl::drop_glue",1),
   ("core::iter::adapters::zip::Zip::impl::drop_glue",1),
   ("core::num::error::ParseIntError::impl::drop_glue",1),
   ("core::num::error::TryFromIntError::impl::drop_glue",1),
   ("core::option::Option::impl::drop_glue",6),
   ("core::result::Result::impl::drop_glue",1),
   ("merlin::transcript::Transcript::impl::drop_glue",1),
   ("std::collections::hash::set::HashSet::impl::drop_glue",1)]

def inGraph (k : Nat) := decide (k < graph.length)

def check (d : Node) :=
  !reserved.contains d.symbol && 0 < d.instances && d.children.all (·.all inGraph)

def boundary (d : Node) :=
  if d.children.isNone then some (d.symbol,d.instances) else none

set_option maxHeartbeats 240000000 in
set_option maxRecDepth 68000 in
theorem verified : graph.all check = true ∧ graph.filterMap boundary = imports := by
  decide +kernel
/-- A path follows either the direct call or one of the concrete function
    arguments. Equal paths of different instances have the union of the
    successor sets. There is no acyclicity or depth restriction. -/
inductive Walk : Nat → Nat → Prop
  | refl (k) : Walk k k
  | step {i j k : Nat} {d : Node} {ts : List Nat}
      (before : Walk i j) (atJ : graph[j]? = some d)
      (out : d.children = some ts) (edge : k ∈ ts) : Walk i k

theorem valid (atJ : graph[j]? = some d) :
    d.symbol ∉ reserved ∧ 0 < d.instances ∧
    (∀ ts, d.children = some ts → ∀ k ∈ ts, k < graph.length) ∧
    (d.children = none → (d.symbol,d.instances) ∈ imports) := by
  have mem := List.mem_of_getElem? atJ
  have h := List.all_eq_true.mp verified.1 _ mem
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  refine ⟨fun p => Bool.noConfusion (h.1.1.symm.trans (List.contains_iff_mem.mpr p)),
    h.1.2,?_,?_⟩
  · intro ts eq k edge
    have tests := h.2
    rw [eq] at tests
    exact of_decide_eq_true (List.all_eq_true.mp (show ts.all inGraph = true from tests) k edge)
  · intro eq
    rw [← verified.2]
    exact List.mem_filterMap.mpr ⟨d,mem,by simp [boundary,eq]⟩

theorem Walk.bound (h : Walk i j) (start : i < graph.length) : j < graph.length := by
  induction h with
  | refl => exact start
  | step _ loc eq edge _ => exact (valid loc).2.2.1 _ eq _ edge

theorem Walk.declaration (h : Walk i j) (start : i < graph.length) :
    ∃ d, graph[j]? = some d ∧ d.symbol ∉ reserved ∧ 0 < d.instances ∧
      (d.children = none → (d.symbol,d.instances) ∈ imports) := by
  have loc := List.getElem?_eq_getElem (h.bound start)
  have ok := valid loc
  exact ⟨_,loc,ok.1,ok.2.1,ok.2.2.2⟩
end
end FormalProof4FHE.HasteBoots.HayateRustSupportGraph
