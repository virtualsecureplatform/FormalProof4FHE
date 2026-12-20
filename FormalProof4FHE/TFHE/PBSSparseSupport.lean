module
public import FormalProof4FHE.TFHE.PBSSparseReduce
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sparse
open Double Triple.Dormant Transcript
open Harmonic (requests Tuple)
open scoped Classical
variable {n : ℕ} (cs : Fin n → Cipher) (k : Tuple n)

theorem zero_mod (x : Z) (h : HalfWave.half*x = 0) : red x = 0 := by
  by_contra hn
  obtain ⟨y,hy⟩ : ∃ y : Z, x*y = 1 := (red_unit x hn).exists_right_inv
  exact HalfWave.nonzero (by
    calc
      HalfWave.half = HalfWave.half * (x*y) := by rw [hy,mul_one]
      _ = 0 := by rw [←mul_assoc,h,zero_mul])

theorem reduce (h : k ∈ Harmonic.residual (requests cs)) :
    ∃ I : Finset (Fin n), I.Nonempty ∧ I ⊆ supp k ∧
      (∑ j ∈ I, bitRow (cs j)) = 0 := by
  rw [Harmonic.mem] at h
  obtain ⟨v,I,hn,hs,he⟩ := mask_bits k h.1
  refine ⟨I,hn,hs,?_⟩
  funext d
  have hc : HalfWave.half * (∑ j ∈ I, coeff (cs j) d) = 0 := by
    have hh : v * Harmonic.dot k (requests cs d) = 0 := by rw [h.2,mul_zero]
    simp only [Harmonic.dot,requests,Finset.mul_sum,←mul_assoc,he,ite_mul,zero_mul,
      ←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter] at hh
    rw [Finset.mul_sum]
    exact hh
  simpa only [Finset.sum_apply,bitRow,map_sum,Pi.zero_apply] using zero_mod _ hc

def small (b : ℕ) :=
  ∃ k ∈ Harmonic.residual (requests cs), (supp k).card ≤ b

def earlier (j : Fin n) (b : ℕ) :=
  (Finset.Iio j).powerset.filter fun I => I.card < b

def matchAt (j : Fin n) (b : ℕ) :=
  ∃ I ∈ earlier j b, bitRow (cs j) = -∑ a ∈ I, bitRow (cs a)

theorem latest (b : ℕ) (h : small cs b) : ∃ j, matchAt cs j b := by
  obtain ⟨k,hk,hb⟩ := h
  obtain ⟨I,hn,hs,he⟩ := reduce cs k hk
  let j := I.max' hn
  have hj : j ∈ I := I.max'_mem hn
  refine ⟨j,I.erase j,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,?_⟩,?_⟩
  · intro a ha
    obtain ⟨hne,ha⟩ := Finset.mem_erase.mp ha
    exact Finset.mem_Iio.mpr (lt_of_le_of_ne (I.le_max' a ha) hne)
  · exact (Finset.card_erase_lt_of_mem hj).trans_le ((Finset.card_le_card hs).trans hb)
  rw [←Finset.add_sum_erase _ _ hj] at he
  exact eq_neg_of_add_eq_zero_left he
end Circuit.Sparse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
