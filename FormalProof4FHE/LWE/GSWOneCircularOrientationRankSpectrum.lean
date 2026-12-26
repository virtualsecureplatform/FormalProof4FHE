import FormalProof4FHE.LWE.GSWOneCircularOrientationRankBound
import FormalProof4FHE.LWE.GSWOneCircularPairedReaderCharacters
import FormalProof4FHE.LWE.GSWOneCircularNativeSpanBand

/-! # Fourier support of the orientation tests -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.OrientationRank

open Prediction
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard)
open NativeDisclosure (Families Bounded Safe)

open PairedReader (wave upper Encodes span_row)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)

section

variable {n : ℕ} {X : Type} [Fintype X]

theorem fourier_rank (A : Matrix X (Bits n) ℝ) (Z : Finset (Bits n))
    (h : ∀ x z, z ∉ Z → coefficient (A.row x) z = 0) : A.rank ≤ Z.card := by
  rw [← Fintype.card_coe]
  refine upper A (fun z : Z ↦ z.val) (fun x ↦ ?_)
  have he : A.row x = ∑ z ∈ Z, coefficient (A.row x) z • wave z := by
    ext t
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [← inversion (A.row x) t]
    refine (Finset.sum_subset (Finset.subset_univ Z)
      (fun z _ hz ↦ by rw [h x z hz,mul_zero])).symm.trans ?_
    exact Finset.sum_congr rfl fun z _ ↦ by rw [wave,NativeSpan.walsh_swap,mul_comm]
  rw [he]
  exact Submodule.sum_mem _ (fun z hz ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨z,hz⟩,rfl⟩))

end

section

/-- For the normalized batch, only the frequencies near half weight
need to be excluded. There is no restriction on which controls are read. -/
theorem outside (hl : Hard dimension) (P : Polynomial ℕ)
    (d : Families) (hd : Bounded P d)
    (h : ∀ᶠ i in atTop, ∀ X, ∀ z ∈ NativeSpan.middle i,
      coefficient ((table i (d i)).row X) z = 0) : Safe d := by
  refine security hl P d hd ?_
  filter_upwards [h] with i hi
  refine (fourier_rank _ (NativeSpan.middle i)ᶜ ?_).trans (NativeSpan.outside_budget i)
  exact fun X z hz ↦ hi X z (by simpa using hz)

/-- The parity, as well as its sign, can depend on the entire normalized view. -/
theorem parity (hl : Hard dimension) (P : Polynomial ℕ)
    (d : Families) (hd : Bounded P d)
    (Z : ∀ i, Finset (Bits (dimension i)))
    (h : ∀ᶠ i in atTop, (Z i).card ≤ NativeHints.budget i ∧ Parity.emptyBits ∈ Z i ∧
      ∀ X, ∃ z ∈ Z i, Encodes (table i (d i)) X z) : Safe d := by
  refine security hl P d hd ?_
  filter_upwards [h] with i hi
  refine (upper _ (fun z : Z i ↦ z.val) ?_).trans ?_
  · intro X
    obtain ⟨z,hz,he⟩ := hi.2.2 X
    exact span_row _ _ ⟨⟨_,hi.2.1⟩,rfl⟩ X ⟨⟨z,hz⟩,he⟩
  simpa using hi.1

end

end FormalProof4FHE.LWE.GSWOneCircular.OrientationRank
