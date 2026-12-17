import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanRandom

/-! # Stability of random probes under sparse changes -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {n m r t : ℕ}
local notation "B" i:arg => Prediction.Bits i

variable (F G : B r → B n) (y : B n)

def disagreement (z : B r) := decide (F z ≠ G z)

def stable (a m : ℕ) :=
  ∃ G : B r → B n, visible G y a m ∧
    ((a*m:ℕ):ℝ) * Degree.mass (disagreement F G) ≤ 1/4

theorem stable_of_visible (a m : ℕ) (h : visible F y a m) :
    stable F y a m := by
  refine ⟨F,h,?_⟩
  simp [Degree.mass,disagreement,Degree.bit]

theorem coupling (X : Fin t → B r) (C : Fin m → B t) :
    detected G y X C ≤ detected F y X C + (1 - avoid (disagreement F G) X) := by
  unfold avoid
  split
  next h =>
    have he : F ∘ X = G ∘ X := by
      funext i
      simpa [disagreement] using h i
    have hp : packed F X C = packed G X C := by unfold packed; rw [he]
    simp [detected,hp]
  unfold detected
  split <;> split <;> norm_num

theorem stable_compress (a m : ℕ) (h : stable F y a m) :
    1 ≤ 4 * (𝔼 X : Fin (a*m) → B r, 𝔼 C : Fin m → B (a*m), detected F y X C) := by
  obtain ⟨G,hg,hb⟩ := h
  have he := Finset.expect_le_expect (s := Finset.univ) (fun X _ ↦
    Finset.expect_le_expect (s := Finset.univ) (fun C _ ↦
      coupling F G y (X : Fin (a*m) → B r) (C : Fin m → B (a*m))))
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
    Finset.expect_sub_distrib,avoid_mean] at he
  have hu := (mass_bounds (disagreement F G)).2
  have hl := one_add_mul_le_pow
    (show (-2:ℝ) ≤ -Degree.mass (disagreement F G) by linarith) (a*m)
  rw [← sub_eq_add_neg] at hl
  linarith only [compress G y a m hg,he,hb,hl]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
