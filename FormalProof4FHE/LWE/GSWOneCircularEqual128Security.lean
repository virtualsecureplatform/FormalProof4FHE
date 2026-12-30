import FormalProof4FHE.LWE.GSWOneCircularEqualWorkSecurity
import FormalProof4FHE.LWE.GSWOneCircularShared128Security

/-! # Equal 128-bit gate budgets for the ordinary assumption and the actual games -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.Equal128
open scoped FormalProof4FHE
open GSWSelfKey Prediction Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open GSWQuadraticPreimageGSW (StoredAdversary)
open LiftBlock (Ordinary)
open Reusable128 (index win)
open Lift128 (samples)
open EqualWork (CheckAll)

section
local notation "g" => native index
local notation "N" => dimension index
local notation "pub" => publicSamples index
local notation "S" => StoredParity.Circuit.wires index
local notation "Attack" => StoredAdversary (native index) (dimension index) (publicSamples index)
local notation "D" => fresh index
variable {ε : ℝ}

/-- All noncomputational conditions for the fresh key distribution
with 2⁸⁹ ordinary LWE samples. -/
theorem check : CheckAll index 8192 (2^128) (2^89) 2000 (2^64) 192 (2^39) 256 :=
  ⟨Shared128.check le_rfl, Lift128.short, ⟨by decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide +kernel⟩

/-- Both the LWE decision test and the GSW adversary have the same
gate cap. The primitive assumption quantifies over tests on one
ordinary binary-secret batch. -/
theorem family (hl : Ordinary 8192 (2^89) 2000 (2^64) (2^128) ε) :
    Operational.Correct index D ∧
    (∀ A : Attack, TwoStage.Bounded index A (2^128) → |win A - 1/2| ≤ ε + 1 / 2^192) ∧
    (∀ F : ViewObserver index, Mixture S F (2^128) → advantage g N pub D F ≤ 2*ε + 1 / 2^192) :=
  EqualWork.family index check hl

theorem normalized (hl : Ordinary 8192 (2^89) 2000 (2^64) (2^128) ε)
    (A : Attack) (ha : TwoStage.Bounded index A (2^128)) :
    |2 * win A - 1| ≤ 2 * (ε + 1 / 2^192) := by
  have he (x : ℝ) : 2*x - 1 = 2*(x - 1/2) := by ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left ((family hl).2.1 A ha) (by norm_num)

/-- An optional numerical advantage target in addition to the gate
cap. The small primitive advantage is an explicit assumption. -/
theorem threshold (hl : Ordinary 8192 (2^89) 2000 (2^64) (2^128) (1 / 2^130)) :
    Operational.Correct index D ∧
    (∀ A : Attack, TwoStage.Bounded index A (2^128) → |2 * win A - 1| ≤ 1 / 2^128) ∧
    (∀ F : ViewObserver index, Mixture S F (2^128) → advantage g N pub D F ≤ 1 / 2^128) :=
  ⟨Reusable128.correct,fun A ha ↦ (normalized hl A ha).trans (by norm_num),
    fun F hf ↦ ((family hl).2.2 F hf).trans (by norm_num)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.Equal128
