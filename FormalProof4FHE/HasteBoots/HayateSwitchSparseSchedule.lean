module
public import FormalProof4FHE.HasteBoots.HayateSwitchSparseReturn
public import FormalProof4FHE.HasteBoots.HayateSwitchOpenObserved

@[expose] public section
/-! Every public stage and every sequence of draws satisfies the
sparse verifier's shape constraints. Duplicates, including the case
where every sampled index coincides, are allowed. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Linked
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model


def sparseRequest (op : Sparse) (r : Digest) (depth : ℕ) (ids : List ℕ) (w : ℕ) :
    Merkle.Request := ⟨r,depth,ids,w,op.symbols,op.siblings⟩

theorem schedule_shape (op : Sparse) (r : Digest) (ids : (P a j).Draws) (base : Bool) :
    Merkle.Shape (sparseRequest op r (P a j).n.log2 (Wire.positions ids)
      (Model.format a j base).width) := by
  have constants : ∀ i : Fin 6,
      (stage i).N.log2 ≤ 32 ∧ 0 < (stage i).draws ∧ (stage i).N = 2^(stage i).N.log2 := by
    decide +kernel
  have count : 0 < (P a j).count := (constants j).2.1
  have power : (P a j).n = 2^(P a j).n.log2 := (constants j).2.2
  refine ⟨(constants j).1,?_,?_,?_,(format_size a j base).1,symbol_size base ids⟩
  · let k : Fin (P a j).count := ⟨0,count⟩
    have mem : (ids k).val ∈ Wire.positions ids :=
      (mem_positions ids (ids k)).mpr (by simp only [picks,mem_image]; exact ⟨k,mem_univ _,rfl⟩)
    exact List.ne_nil_of_mem mem
  · have le : (Wire.positions ids).Pairwise (· ≤ ·) :=
      (List.pairwise_mergeSort' (· ≤ ·) _).sublist (List.dedup_sublist _)
    have ne : (Wire.positions ids).Pairwise (· ≠ ·) := List.nodup_dedup _
    exact (le.and ne).imp fun h => lt_of_le_of_ne h.1 h.2
  · intro i hi
    change i ∈ Wire.positions ids at hi
    rw [position_order] at hi
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
    exact lt_of_lt_of_eq k.isLt power

end Linked

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
