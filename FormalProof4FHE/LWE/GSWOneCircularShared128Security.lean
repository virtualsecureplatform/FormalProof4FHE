import FormalProof4FHE.LWE.GSWOneCircularSharedLiftSecurity
import FormalProof4FHE.LWE.GSWOneCircularLift128Security

/-! # The 128-bit work target with an additive LWE reduction cost -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.Shared128
open scoped FormalProof4FHE
open GSWSelfKey Prediction Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open GSWQuadraticPreimageGSW (StoredAdversary)
open LiftBlock (Ordinary)
open FiniteWork (Check)
open Reusable128 (index win)
open Lift128 (samples short)

section

local notation "g" => native index
local notation "N" => dimension index
local notation "pub" => publicSamples index
local notation "S" => StoredParity.Circuit.wires index
local notation "Attack" => StoredAdversary (native index) (dimension index) (publicSamples index)
local notation "D" => fresh index
variable {ε : ℝ}

/-! ## Exact overhead in the two-stage game -/

/-- Preparing all fixed offsets and handling the challenge choice.
The 2¹²⁸ gates of the GSW adversary are charged separately. -/
def overhead := SparseShift.cost index 2000 + 3

theorem exact_cost :
    overhead = 169020816076355278775997963828485048003 ∧
    overhead + 2^128 = 509303182997293742239372571260253259459 ∧
    overhead + 171261550844583184687376643603283163453 = 2^128 ∧
    overhead ≤ 2^127 := by
  decide +kernel

theorem check {b : ℕ} (hb : b ≤ 2^128) : Check index 8192 (b+2) (192+4) := by
  have hc := Lift128.check
  refine ⟨hc.positive,hc.budget,hc.inner,?_,hc.statistics⟩
  refine ⟨13733228507,by decide +kernel,?_⟩
  exact (Nat.add_le_add_right (Nat.add_le_add_right hb 2) 1).trans_lt (by decide +kernel)

/-- For any smaller work budget, the LWE gate requirement decreases
by exactly the same amount. The statistical margin is unchanged. -/
theorem transfer {b t : ℕ} (hb : b ≤ 2^128) (ht : overhead + b ≤ t)
    (hl : Ordinary 8192 samples 2000 (2^64) t ε) :
    Operational.Correct index D ∧
    (∀ A : Attack, TwoStage.Bounded index A b → |win A - 1/2| ≤ ε + 1 / 2^192) ∧
    (∀ F : ViewObserver index, Mixture S F b → advantage g N pub D F ≤ 2*ε + 1 / 2^192) := by
  refine SharedLift.family index (check hb) short ?_ hl
  rw [SharedLift.charge,add_comm b 3,← add_assoc]
  exact ht

/-! ## Concrete bounds at either work cap -/

/-- A convenient sufficient LWE gate cap for a 2¹²⁸-gate GSW
adversary. This is strictly below 2¹²⁹ ordinary gates. -/
theorem family (hl : Ordinary 8192 samples 2000 (2^64) (3*2^127) ε) :
    Operational.Correct index D ∧
    (∀ A : Attack, TwoStage.Bounded index A (2^128) → |win A - 1/2| ≤ ε + 1 / 2^192) ∧
    (∀ F : ViewObserver index, Mixture S F (2^128) → advantage g N pub D F ≤ 2*ε + 1 / 2^192) :=
  transfer le_rfl (by rw [exact_cost.2.1]; decide +kernel) hl

/-- If the premise stops at exactly 2¹²⁸ ordinary gates, deduct the
proved cost. The remaining GSW budget is strictly larger than 2¹²⁷. -/
def remaining := 171261550844583184687376643603283163453

theorem remaining_bounds : 2^127 < remaining ∧ remaining < 2^128 := by decide +kernel

theorem at_same_cap (hl : Ordinary 8192 samples 2000 (2^64) (2^128) ε) :
    Operational.Correct index D ∧
    (∀ A : Attack, TwoStage.Bounded index A remaining → |win A - 1/2| ≤ ε + 1 / 2^192) ∧
    (∀ F : ViewObserver index, Mixture S F remaining → advantage g N pub D F ≤ 2*ε + 1 / 2^192) :=
  transfer remaining_bounds.2.le exact_cost.2.2.1.le hl

theorem normalized (hl : Ordinary 8192 samples 2000 (2^64) (3*2^127) ε)
    (A : Attack) (ha : TwoStage.Bounded index A (2^128)) :
    |2 * win A - 1| ≤ 2 * (ε + 1 / 2^192) := by
  have he (x : ℝ) : 2*x - 1 = 2*(x - 1/2) := by ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left ((family hl).2.1 A ha) (by norm_num)

/-- An optional numerical advantage target in addition to the gate
cap. The small primitive advantage is an explicit assumption. -/
theorem threshold (hl : Ordinary 8192 samples 2000 (2^64) (3*2^127) (1 / 2^130)) :
    Operational.Correct index D ∧
    (∀ A : Attack, TwoStage.Bounded index A (2^128) → |2 * win A - 1| ≤ 1 / 2^128) ∧
    (∀ F : ViewObserver index, Mixture S F (2^128) → advantage g N pub D F ≤ 1 / 2^128) :=
  ⟨Reusable128.correct,fun A ha ↦ (normalized hl A ha).trans (by norm_num),
    fun F hf ↦ ((family hl).2.2 F hf).trans (by norm_num)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.Shared128
