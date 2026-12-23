import FormalProof4FHE.LWE.GSWOneCircularMaskChanges

/-! # Charging only the rank of quadratic changes, with one narrow binary LWE test -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Shear
open Restriction Prediction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
  Tangent.Clique

variable (D : ∀ k, ViewObserver k)
local notation "L" k:arg => Layout.affine (native k) (dimension k) (publicSamples k)

def challenge (k : ℕ) :=
  NoiseFlooding.reduction (fresh k) (test (native k) (publicSamples k) (D k) (L k))

noncomputable def expense (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (dimension k) (count k) (narrow k)) (challenge D k)

noncomputable def changeRank (k : ℕ) :=
  rank (native k) (publicSamples k) (fresh k) (D k) (L k)

theorem changeRank_eq (k : ℕ) :
    changeRank D k = Module.finrank ℝ (Submodule.span ℝ (Set.range fun A ↦
      fun (s : Bits (dimension k)) (x : Fin (count k) → ZMod (modulus k)) ↦
        let X := centered (native k) (publicSamples k) (fresh k) (D k) A
        X (x + Layout.cross (native k) (dimension k) (publicSamples k)
          (GSWSelfKey.binaryEmbed s)) - X x)) := by
  let f := fun Q : Bits (dimension k) → Fin (count k) → ZMod (modulus k) ↦
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun A ↦
      fun (s : Bits (dimension k)) (x : Fin (count k) → ZMod (modulus k)) ↦
        let X := centered (native k) (publicSamples k) (fresh k) (D k) A
        X (x + Q s) - X x))
  exact congrArg f (funext (quadratic (n := dimension k) (native k) (publicSamples k)))

noncomputable def remainder (k : ℕ) :=
  let Q := fun s : Bits (dimension k) ↦
    Layout.cross (native k) (dimension k) (publicSamples k) (GSWSelfKey.binaryEmbed s)
  (𝔼 A, functional Q A (centered (native k) (publicSamples k) (fresh k) (D k) (A - L k))) / 2

theorem residual_eq (k : ℕ) :
    Direct.curve (native k) (publicSamples k) (fresh k) (D k) ∅ - remainder D k =
      2 * gap (native k) (publicSamples k) (fresh k) (D k) (L k) := by
  have h := identity (native k) (publicSamples k) (fresh k) (D k) (L k)
  rw [show missing (native k) (publicSamples k) (L k) = _ from
    funext (quadratic (n := dimension k) (native k) (publicSamples k))] at h
  unfold remainder
  dsimp only
  linarith

theorem rank_bound (k : ℕ) : (remainder D k)^2 ≤ (changeRank D k : ℝ) / 2^(dimension k) := by
  have h := residual_eq D k
  have he : remainder D k = Direct.curve (native k) (publicSamples k) (fresh k) (D k) ∅ -
      2 * gap (native k) (publicSamples k) (fresh k) (D k) (L k) := by linarith
  rw [he]
  exact squared (native k) (publicSamples k) (fresh k) (D k) (L k)

theorem circular_iff (hc : negligible (fun k ↦ ENNReal.ofReal (expense D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remainder D k|) := by
  have hw := Restriction.wide_negligible (r := dimension)
    (fun k ↦ test (native k) (publicSamples k) (D k) (L k)) hc
  simp_rw [← Direct.origin]
  apply Internal.Shuffle.transfer
  refine negligible_of_le ?_ (negligible_ofReal_add hw hw)
  intro k
  apply ENNReal.ofReal_le_ofReal
  rw [residual_eq, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), two_mul,
    advantage_eq_boolDistAdvantage]
  exact le_rfl

theorem of_change_rank (hc : negligible (fun k ↦ ENNReal.ofReal (expense D k)))
    (hr : ∀ᶠ k in Filter.atTop, changeRank D k * 2^k ≤ 2^(dimension k)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  rw [circular_iff D hc]
  refine negligible_of_le ?_ (sqrt_decay _ hr)
  intro k
  apply ENNReal.ofReal_le_ofReal
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact rank_bound D k

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Shear
