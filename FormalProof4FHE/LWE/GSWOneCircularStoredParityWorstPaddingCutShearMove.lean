import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutShear

/-! # Variation bound for a random rank one shift -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)



section
variable {α : Type} [AddCommGroup α] [Fintype α]

noncomputable def moveSize (f : α → ℝ) (z : α) := 𝔼 x, |f (x+z) - f x|

theorem move_sum {ι : Type} (f : α → ℝ) (z : ι → α) (s : Finset ι) :
    moveSize f (∑ i ∈ s, z i) ≤ ∑ i ∈ s, moveSize f (z i) := by
  induction s using Finset.induction_on with
  | empty => simp [moveSize]
  | @insert i s hi' ih =>
    rw [Finset.sum_insert hi',Finset.sum_insert hi']
    let a := ∑ j ∈ s, z j
    have he : moveSize f (z i) = 𝔼 x, |f (x+a+z i) - f (x+a)| :=
      (Fintype.expect_equiv (Equiv.addRight a) _ (fun x ↦ |f (x+z i)-f x|) (fun _ ↦ rfl)).symm
    rw [he]
    refine le_trans ?_ (add_le_add le_rfl ih)
    unfold moveSize
    rw [← Finset.expect_add_distrib]
    apply Finset.expect_le_expect
    intro x _
    rw [add_comm (z i),← add_assoc]
    exact abs_sub_le _ _ _

end

noncomputable def shearSmooth (m : ℕ) (f : Coefficients k → ℝ) (A : Coefficients k) :=
  𝔼 w : Slopes k m, shearMean k f w A

theorem move_single (hk : 1 ≤ k) (hd : m < 2^d) (f : Coefficients k → ℝ)
    (hf : ∀ A, f A ∈ Set.Icc (0:ℝ) 1) (i : Fin N) (x : NoiseT)
    (r : ℝ) (hr : 0 ≤ r) (hm : 1 ≤ r^2 * ((m:ℝ)+1)) :
    moveSize (shearSmooth k m f) (moveColumn k i (fun j ↦ (2:T)^d * x j)) ≤ r := by
  let z := moveColumn k i (fun j ↦ (2:T)^d * x j)
  let G := fun (w : Slopes k m) A ↦ 𝔼 a, shearMean k f (Function.update w i a) A
  have he (A) : shearSmooth k m f A = 𝔼 w, G w A :=
    (slope_resample (fun w : Slopes k m ↦ shearMean k f w A) i).symm
  simp only [moveSize,he,← Finset.expect_sub_distrib]
  refine (Finset.expect_le_expect (fun _ _ ↦ Finset.abs_expect_le _ _)).trans ?_
  rw [Finset.expect_comm]
  conv_rhs => rw [← Finset.expect_const (Finset.univ_nonempty (α := Slopes k m)) r]
  apply Finset.expect_le_expect
  intro w _
  refine move_mean _ _ (shear_parallel k hk hd f w i x) ?_ r hr (by simpa using hm)
  intro a A
  constructor
  · exact Finset.expect_nonneg (fun _ _ ↦ (hf _).1)
  conv_rhs => rw [← Finset.expect_const (Finset.univ_nonempty (α := NoiseT)) (1:ℝ)]
  exact Finset.expect_le_expect (fun _ _ ↦ (hf _).2)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
