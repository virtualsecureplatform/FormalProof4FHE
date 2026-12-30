import FormalProof4FHE.LWE.GSWOneCircularLiftWorkSecurity
import FormalProof4FHE.LWE.GSWOneCircularReusable128Security

/-! # Reusable fresh GSW at a fixed gate bound from short binary LWE -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.Lift128
open scoped FormalProof4FHE
open GSWSelfKey Prediction Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open GSWQuadraticPreimageGSW (StoredAdversary)
open PublicChallenge (levels)
open LiftGates (bill)
open LiftBlock (Ordinary)
open LiftBudget (Short)
open FiniteWork (Check)
open Reusable128 (index win)

section

local notation "M" => count index
local notation "C" => ((dimension index+1) * levels index)
variable {ε : ℝ}
local notation "g" => native index
local notation "N" => dimension index
local notation "pub" => publicSamples index
local notation "S" => StoredParity.Circuit.wires index
local notation "Attack" => StoredAdversary (native index) (dimension index) (publicSamples index)
local notation "D" => fresh index

/-! ## A 2,000-bit LWE word for the existing fresh GSW parameters -/

/-- The first group supplies the stored key, the second the public
challenge. All columns belong to a single ordinary binary LWE table. -/
def samples := M+C

theorem count_eq : samples = 21127602009544315948723082831782483 := by
  decide +kernel

set_option exponentiation.threshold 600 in
theorem check : Check index 8192 (2^128) (192+4) := by
  have hc := Reusable128.check
  have h : (2:ℕ)^(192+4) ≤ 2^549 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 192+4 ≤ 549)
  exact ⟨hc.positive,hc.budget,hc.inner,hc.block,(Nat.mul_le_mul_left _ h).trans hc.statistics⟩

set_option exponentiation.threshold 600 in
theorem short : Short index 2000 (2^64) (192+4) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  exact le_trans (by decide +kernel : M * 2^(192+4) ≤ 2^320)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide +kernel : 320 ≤ retries index))

theorem costs :
    bill 2000 (2*2^128+3) ≤ 2^140 ∧ bill 2000 (2^128) ≤ 2^139 := by
  decide +kernel

/-! ## A conditional two-stage guarantee for 2¹²⁸ Boolean gates -/

/-- The single computational premise is an ordinary binary LWE
advantage bound for this specified table. Its truth is not asserted. -/
theorem family (hl : Ordinary 8192 samples 2000 (2^64) (2^140) ε) :
    Operational.Correct index D ∧
    (∀ A : Attack, TwoStage.Bounded index A (2^128) → |win A - 1/2| ≤ ε + 1 / 2^192) ∧
    (∀ F : ViewObserver index, Mixture S F (2^128) → advantage g N pub D F ≤ 2*ε + 1 / 2^192) :=
  LiftWork.family index check short costs.1 hl

theorem stored (hl : Ordinary 8192 samples 2000 (2^64) (2^139) ε)
    (F : ViewObserver index) (hf : Mixture S F (2^128)) :
    advantage g N pub D F ≤ 2*ε + 1 / 2^192 :=
  LiftWork.stored index check short costs.2 hl F hf

theorem normalized (hl : Ordinary 8192 samples 2000 (2^64) (2^140) ε)
    (A : Attack) (ha : TwoStage.Bounded index A (2^128)) :
    |2 * win A - 1| ≤ 2 * (ε + 1 / 2^192) := by
  have he (x : ℝ) : 2*x - 1 = 2*(x - 1/2) := by ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left ((family hl).2.1 A ha) (by norm_num)

/-- A separate, sufficient numerical hypothesis if both normalized
advantage and stored distinguishing gap must be at most 2⁻¹²⁸.
This extra threshold does not follow from a work budget alone. -/
theorem threshold (hl : Ordinary 8192 samples 2000 (2^64) (2^140) (1 / 2^130)) :
    Operational.Correct index D ∧
    (∀ A : Attack, TwoStage.Bounded index A (2^128) → |2 * win A - 1| ≤ 1 / 2^128) ∧
    (∀ F : ViewObserver index, Mixture S F (2^128) → advantage g N pub D F ≤ 1 / 2^128) :=
  ⟨Reusable128.correct,fun A ha ↦ (normalized hl A ha).trans (by norm_num),
    fun F hf ↦ ((family hl).2.2 F hf).trans (by norm_num)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.Lift128
