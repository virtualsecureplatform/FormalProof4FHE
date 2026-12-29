module
public import FormalProof4FHE.HasteBoots.HayateRustSupportCoverage
public import FormalProof4FHE.HasteBoots.HayateRustExternalSites

@[expose] public section
/-!
# Connect monitored external links to local helper routes
-/
namespace FormalProof4FHE.HasteBoots.HayateRustSupportDispatch

open HayateRustMir HayateRustSource HayateRustSource.Support HayateRustSupportSites
open HayateRustSupportCoverage
open HayateRustSource.External (Link atBlock)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i : Nat} {bb : Block} {entry : Link}
/-- Exact spellings of the primitive entry points in the release model. -/
def active : List String :=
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
   "pcs::utils::hash::impl::output_reset"]

def alternate : List String :=
  ["helper::transcript::impl::new_classical",
   "helper::transcript::impl::new_classical_atomic_ntt",
   "helper::transcript::impl::new_classical_atomic_phases",
   "helper::transcript::impl::new_classical_atomic_zerocheck",
   "helper::transcript::impl::new_direct_extension",
   "digest::digest::impl::digest",
   "pcs::utils::hash::Hash::new<Blake3Hash>",
   "pcs::utils::hash::impl::update_hash_value<Blake3Hash>",
   "pcs::utils::hash::impl::output_reset<Blake3Hash>"]

abbrev worker := "rayon::iter::ParallelIterator::try_for_each"

def special (name : String) :=
  active.contains name || alternate.contains name || name == worker

/-- Match every external link to the projected terminator, including
    the distinction between primitive and local helper semantics. -/
def check (i : Nat) (bb : Block) :=
  match atBlock i bb.number with
  | none => true
  | some entry =>
    match bb.endOp with
    | .invoke _ fn _ =>
      let symbol := entry.decl.symbol
      if special symbol then (required i fn).isNone else
        required i fn == some [underlying symbol]
    | _ => false

set_option maxHeartbeats 320000000 in
set_option maxRecDepth 69000 in
theorem verified : (List.range count).all (fun i =>
    (methods i).blocks.all (check i)) = true := by
  decide +kernel
theorem decision (top : i < count) (mem : bb ∈ (methods i).blocks)
    (link : atBlock i bb.number = some entry) :
    ∃ j fn k, bb.endOp = .invoke j fn k ∧
      required i fn = if special entry.decl.symbol then none
        else some [underlying entry.decl.symbol] := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp verified _ (List.mem_range.mpr top)) _ mem
  simp only [check,link] at ok
  split at ok
  · rename_i j fn k term
    refine ⟨j,fn,k,term,?_⟩
    split <;> simp_all
  · cases ok

theorem helper (top : i < count) (mem : bb ∈ (methods i).blocks)
    (link : atBlock i bb.number = some entry) (localOp : special entry.decl.symbol = false) :
    ∃ r ∈ roots i, r.number = bb.number ∧
      ∃ d, graph[r.target]? = some d ∧ d.symbol = underlying entry.decl.symbol := by
  obtain ⟨j,fn,k,term,matchOp⟩ := decision top mem link
  simp only [localOp,Bool.false_eq_true,ite_false] at matchOp
  obtain ⟨r,site,num,_,_,d,loc,matchesName⟩ := covered top mem term matchOp
  exact ⟨r,site,num,d,loc,List.mem_singleton.mp (matchesName.resolve_left (by simp))⟩
end
end FormalProof4FHE.HasteBoots.HayateRustSupportDispatch
