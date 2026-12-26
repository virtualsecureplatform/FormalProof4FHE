module
public import FormalProof4FHE.TFHE.PBSOrderMixBlock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.OrderMix
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Letters (WordPair Alphabet letter)
open ShuffleSum (preimage disp fibres)
variable (L U V : List Z) (I : Finset ℕ) (j : ℕ)
set_option exponentiation.threshold 20000

/-- The order is exactly 2^(j+1). Only powers of two are used. -/
def layer (j : ℕ) (a : Z) := (2:Z)^j*a = HalfWave.half

def slice := L.filter fun a => decide (layer j a)
def full (L : List Z) (I : Finset ℕ) := ∀ i ∈ I, 10 ≤ (slice L i).length

theorem smaller (a : Z) {i : ℕ} (h : layer i a) (hi : i < j) :
    (2:Z)^j*a = 0 := by
  rw [show j = (j-(i+1))+(1+i) by omega,pow_add,pow_add,pow_one,mul_assoc,mul_assoc,h,
    show 2*HalfWave.half = 0 by decide,mul_zero]

theorem distinct (a : Z) {i : ℕ} (h : layer i a) (hi : i < j) : ¬layer j a := by
  rw [layer,smaller j a h hi]
  decide

theorem separate (p : Z → Bool)
    (hu : U.Subperm (L.filter p)) (hv : V.Subperm L) (he : ∀ a ∈ V, p a = false) :
    (U ++ V).Subperm L := by
  refine List.subperm_iff_count.mpr fun b => ?_
  rw [List.count_append]
  by_cases hb : b ∈ V
  · have hn : b ∉ U := fun hx => by
      have hh := (List.mem_filter.mp (hu.subset hx)).2
      rw [he b hb] at hh
      contradiction
    rw [List.count_eq_zero_of_not_mem hn,zero_add]
    exact List.subperm_iff_count.mp hv b
  rw [List.count_eq_zero_of_not_mem hb,add_zero]
  exact List.subperm_iff_count.mp (hu.trans List.filter_sublist.subperm) b

theorem cross {α : Type} (X Y Z W : List α) :
    ((X ++ Y) ++ (Z ++ W)).Perm ((X ++ Z) ++ (Y ++ W)) := by
  simp only [List.append_assoc]
  exact (List.perm_append_comm_assoc _ _ _).append_left _
end Circuit.OrderMix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
