import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingLocal

/-! # Uniform coverage of every translated mask -/

open OracleComp Matrix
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
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

open Correction.Affine.Digits.BinaryTemplates (product)

variable (p : ℕ) (s : Secret k) (C : Pad k)

noncomputable def good (A : Pad k) : ℝ :=
  if 2 ≤ (p:ℝ) * localScore k f s (A + C) 0 then 1 else 0

theorem good_mass (hs : 3 ≤ (p:ℝ) * score k f s) :
    1 ≤ (p:ℝ) * 𝔼 A, good k f p s C A := by
  have ht : (𝔼 A : Pad k, localScore k f s (A+C) 0) = score k f s := by
    rw [← mean_local]
    exact Fintype.expect_equiv (Equiv.addRight C) _ _ (fun _ ↦ rfl)
  have hh := Finset.expect_le_expect (s := Finset.univ)
    (f := fun A ↦ (p:ℝ)*localScore k f s (A+C) 0)
    (g := fun A ↦ 2 + (p:ℝ)*good k f p s C A) (by
      intro A _
      unfold good
      split
      · have := mul_le_mul_of_nonneg_left (local_bounds k f s (A+C) 0).2 (Nat.cast_nonneg p)
        linarith
      · linarith)
  rw [← Finset.mul_expect,Finset.expect_add_distrib,← Finset.mul_expect,
    Finset.expect_const Finset.univ_nonempty,ht] at hh
  linarith

noncomputable def missed {m : ℕ} (U : Fin m → Pad k) :=
  ∏ i, (1 - good k f p s C (U i))

theorem missed_bound (hs : 3 ≤ (p:ℝ) * score k f s) (b : ℕ) :
    (𝔼 U : Fin (p*b) → Pad k, missed k f p s C U) ≤ (1/2:ℝ)^b := by
  unfold missed
  rw [product (fun _ : Fin (p*b) ↦ fun A ↦ 1 - good k f p s C A)]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty,pow_mul]
  have hl : 0 ≤ 𝔼 A, good k f p s C A :=
    Finset.expect_nonneg fun _ _ ↦ by unfold good; split <;> norm_num
  have hu : (𝔼 A, good k f p s C A) ≤ 1 :=
    Finset.expect_le Finset.univ_nonempty fun _ _ ↦ by unfold good; split <;> norm_num
  exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hu) _)
    (ProbeSpan.miss_decay hl hu p (good_mass k f p s C hs)) _

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
