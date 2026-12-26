module
public import FormalProof4FHE.TFHE.PBSMixedCountApply
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.MixedCount
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Letters (Alphabet)
open ShuffleSum (fibres disp preimage)

open Letters (places)
variable {n : ℕ} (q : Tuple n) (a b : C) (L : List C)

def count := (places q (point (a*b))).card
def copies := if large b then (count q a b - 1)/2 else 0

def pool := (Finset.univ : Finset C).toList.flatMap fun u =>
  List.replicate (copies q a u) u

theorem length : (pool q a).length = ∑ b, copies q a b := by
  simp only [pool,List.length_flatMap,List.length_replicate]
  rw [←List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]

theorem frequency : (pool q a).count b = copies q a b := by
  rw [pool,List.count_flatMap,←List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset,Finset.sum_eq_single b]
  · simp
  · intro c _ hc
    simp [List.count_replicate,hc]
  simp

theorem present (h : b ∈ (pool q a).take 16) : large b ∧
    2 * ((pool q a).take 16).count b + 1 ≤ count q a b := by
  have hh := List.count_pos_iff.mpr h
  have he := List.Sublist.count_le b (List.take_sublist 16 (pool q a))
  rw [frequency,copies] at he
  split at he <;> first | exact ⟨‹large b›, by omega⟩ | omega
end Circuit.MixedCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
