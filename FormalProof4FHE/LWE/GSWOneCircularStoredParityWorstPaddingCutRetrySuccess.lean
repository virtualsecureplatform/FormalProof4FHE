import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRetryAssemble

/-! # Simultaneous correctness by summing over the live pairs -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix.Roll

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)


local notation "Active" => {j : Edge k // live k l j}

theorem simultaneous (h : Room) (F : Batch l → System k) {b : ℝ}
    (hr : ∀ j, live k l j → risk k h j (fun X ↦ F X j) ≤ b) :
    1 ≤ success k h F (tolerance k) + (Fintype.card Active:ℝ)*b := by
  let loss := fun (s : Secret l) (A : Pad l) (j : Active) ↦
    flag (fails k h j.val (fun X ↦ F X j.val) s A)
  have hs : (𝔼 s, 𝔼 A, ∑ j, loss s A j) ≤ (Fintype.card Active:ℝ)*b := by
    simp only [Finset.expect_sum_comm]
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using!
      Finset.sum_le_sum (s := Finset.univ) (fun (j : Active) _ ↦ hr j.val j.property)
  refine le_trans ?_ (add_le_add le_rfl hs)
  simp only [success,Pair.instanceDraw,Span.bind_E,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    ← Finset.expect_add_distrib]
  apply Finset.le_expect Finset.univ_nonempty
  intro s _
  apply Finset.le_expect Finset.univ_nonempty
  intro A _
  let dist := ProbComp.sampleIID (count l) (narrow l)
  rw [← expectation_const dist (∑ j, loss s A j),← expectation_add]
  conv_lhs => rw [← expectation_const dist (1:ℝ)]
  unfold dist
  unfold expectation
  apply Finset.sum_le_sum
  intro e _
  by_cases hx : e ∈ support (ProbComp.sampleIID (count l) (narrow l))
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    have hn (j : Active) (_ : j ∈ Finset.univ) : 0 ≤ loss s A j := by
      unfold loss flag
      split <;> norm_num
    dsimp only
    split
    · exact le_add_of_nonneg_right (Finset.sum_nonneg hn)
    next hf =>
      unfold covers at hf
      push Not at hf
      obtain ⟨j,hj,hb⟩ := hf
      have he : fails k h j (fun X ↦ F X j) s A := by
        refine ⟨e,fun i ↦ ?_,not_le.mpr hb⟩
        exact narrow_support_bound l _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply
          _ _ e hx i)
      rw [zero_add]
      have hl := Finset.single_le_sum hn (Finset.mem_univ (⟨j,hj⟩ : Active))
      simpa only [loss,flag,ite_eq_left he] using hl
  simp only [probOutput_eq_zero_of_not_mem_support hx,ENNReal.toReal_zero,zero_mul,le_refl]

end Mini.Remix.Roll

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
