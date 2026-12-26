module
public import FormalProof4FHE.TFHE.PBSHalfWaveTest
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

def supp := Finset.univ.filter (fun j => k j ≠ 0)

/-- At the last nonzero doubling, the coefficients are zero or half
the modulus. This step may delete positions, never add them. -/
theorem last {a : ℕ} (h : ∃ j, k j ≠ 0) (hz : ∀ j, 2^a * k j = 0) :
    ∃ v : Z, (∃ j, v*k j ≠ 0) ∧ ∀ j, v*k j = 0 ∨ v*k j = HalfWave.half := by
  induction a generalizing k with
  | zero =>
    obtain ⟨j,hj⟩ := h
    exact (hj (by simpa using hz j)).elim
  | succ a ih =>
    by_cases he : ∃ j, 2*k j ≠ 0
    · have hu (j) : (2:Z)^a * (2*k j) = 0 := by rw [←mul_assoc,←pow_succ,hz]
      obtain ⟨v,⟨j,hj⟩,hv⟩ := ih (fun j => 2*k j) he hu
      exact ⟨v*2,⟨j,by rwa [mul_assoc]⟩,fun i => by rw [mul_assoc];exact hv i⟩
    refine ⟨1,by simpa using h,fun i => ?_⟩
    rw [one_mul,←HalfWave.order_two,←two_mul]
    exact not_not.mp (not_exists.mp he i)

theorem mask_bits (hk : k ≠ 0) :
    ∃ (v : Z) (I : Finset (Fin n)), I.Nonempty ∧ I ⊆ supp k ∧
      ∀ j, v*k j = if j ∈ I then HalfWave.half else 0 := by
  have h : ∃ j, k j ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  have hz (j) : 2^16 * k j = 0 := by rw [show (2:Z)^16 = 0 by decide +kernel,zero_mul]
  obtain ⟨v,⟨i,hi⟩,hu⟩ := last k h hz
  let I := Finset.univ.filter (fun j => v*k j ≠ 0)
  refine ⟨v,I,⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩,?_,?_⟩
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h' =>
      (Finset.mem_filter.mp hj).2 (by rw [h',mul_zero])⟩
  intro j
  simp only [I,Finset.mem_filter,Finset.mem_univ,true_and]
  rcases hu j with hj|hj <;> simp [hj,HalfWave.nonzero]
end Circuit.Sparse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
