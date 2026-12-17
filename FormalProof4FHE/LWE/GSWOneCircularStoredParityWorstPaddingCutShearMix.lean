import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutShearMove

/-! # Mixing mask columns with one rank one shift and bounded remainders -/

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



def shearLow (d : ℕ) (Y : Coefficients k) : Coefficients k :=
  fun j i ↦ ↑((Y j i).val % 2^d)

theorem move_high (hk : 1 ≤ k) (hd : m < 2^d) (f : Coefficients k → ℝ)
    (hf : ∀ A, f A ∈ Set.Icc (0:ℝ) 1) (Y : Coefficients k)
    (r : ℝ) (hr : 0 ≤ r) (hm : 1 ≤ r^2 * ((m:ℝ)+1)) :
    moveSize (shearSmooth k m f) (Y - shearLow k d Y) ≤ N*r := by
  let v := fun i (j : Edge k) ↦ (↑((Y j i).val / 2^d) : T)
  let z := fun i ↦ moveColumn k i (fun j ↦ (2:T)^d * v i j)
  have he : Y - shearLow k d Y = ∑ i, z i := by
    funext j i
    rw [Finset.sum_apply,Finset.sum_apply]
    simp only [z,moveColumn,Pi.single_apply,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
      Pi.sub_apply,shearLow,v]
    have ha := congrArg (Nat.cast : ℕ → T) (Nat.mod_add_div (Y j i).val (2^d))
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_zmod_val] at ha
    exact sub_eq_iff_eq_add'.mpr ha.symm
  rw [he]
  refine (move_sum _ z Finset.univ).trans (le_trans (b := ∑ _i : Fin N, r)
    (Finset.sum_le_sum (fun i _ ↦ move_single k hk hd f hf i (v i) r hr hm)) ?_)
  simp

noncomputable def mixedMaskMean (m d : ℕ) (f : Coefficients k → ℝ) (A : Coefficients k) :=
  𝔼 Y, shearSmooth k m f (A + shearLow k d Y)

theorem smooth_average (m : ℕ) (f : Coefficients k → ℝ) (A : Coefficients k) :
    (𝔼 Y, shearSmooth k m f (A + Y)) = 𝔼 X, f X := by
  have he (z : Coefficients k) : (𝔼 Y, f (A + Y + z)) = 𝔼 X, f X :=
    Fintype.expect_equiv ((Equiv.addLeft A).trans (Equiv.addRight z)) _ _ (fun _ ↦ rfl)
  unfold shearSmooth
  rw [Finset.expect_comm]
  unfold shearMean
  conv_lhs =>
    arg 2
    ext w
    rw [Finset.expect_comm]
  simp only [he,Finset.expect_const Finset.univ_nonempty]

theorem shear_mixing (hk : 1 ≤ k) (hd : m < 2^d) (f : Coefficients k → ℝ)
    (hf : ∀ A, f A ∈ Set.Icc (0:ℝ) 1) (r : ℝ) (hr : 0 ≤ r)
    (hm : 1 ≤ r^2 * ((m:ℝ)+1)) :
    (𝔼 A, |(𝔼 X, f X) - mixedMaskMean k m d f A|) ≤ N*r := by
  let G := shearSmooth k m f
  have he (A : Coefficients k) : (𝔼 X, f X) - mixedMaskMean k m d f A =
      𝔼 Y, (G (A+Y) - G (A+shearLow k d Y)) := by
    rw [Finset.expect_sub_distrib]
    exact congrArg (fun x ↦ x - mixedMaskMean k m d f A) (smooth_average k m f A).symm
  simp only [he]
  refine (Finset.expect_le_expect (fun _ _ ↦ Finset.abs_expect_le _ _)).trans ?_
  rw [Finset.expect_comm]
  conv_rhs => rw [← Finset.expect_const (Finset.univ_nonempty (α := Coefficients k)) ((N:ℝ)*r)]
  apply Finset.expect_le_expect
  intro Y _
  refine le_trans (le_of_eq ?_) (move_high k hk hd f hf Y r hr hm)
  unfold moveSize
  apply Fintype.expect_equiv (Equiv.addRight (shearLow k d Y))
  intro A
  change _ = |G (A + shearLow k d Y + (Y - shearLow k d Y)) - G (A + shearLow k d Y)|
  rw [add_assoc,add_sub_cancel]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
