import FormalProof4FHE.LWE.GSWOneCircularConcreteBudgetSecurity

/-! # A concrete reusable GSW instance at a 128-bit gate budget -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.Gate128
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWAccumulator GSWMasking GSWPublicKey
open GSWQuadraticPreimageGSW (StoredAdversary)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FiniteBlock (Ordinary work bias)
open Finset
open ConcreteBudget (Check keyBits)

/-! ## An explicit work budget of two to the power 128 -/

section

/-- This parameter was selected by the finite gate and correctness
inequalities. The ordinary LWE advantage at these parameters is a premise. -/
def index := 741

theorem check : Check index 8192 (2^128) (2^227) 643 := by
  constructor <;> decide +kernel

theorem layout :
    dimension index = 449831145654464 ∧ width index = 550564 ∧
    publicSamples index = 247660834876104869743 ∧
    count index = 111405557086059534326659930305782383 ∧
    2^184 < keyBits index ∧ keyBits index < 2^185 := by
  decide +kernel

theorem sampler :
    modulus index = 2^550564 ∧ wideRadius index = 2^549822 ∧ retries index = 550564 := by
  refine ⟨?_,?_,by decide +kernel⟩
  · unfold modulus
    rw [show scale index ^ 2 = 550564 by decide +kernel]
  · unfold wideRadius weight radius
    rw [← pow_add]
    exact congrArg (fun n : ℕ ↦ (2:ℕ)^n) (by decide +kernel)

theorem correct : Operational.Correct index (fresh index) :=
  ConcreteBudget.correct index check.positive check.budget

/-- This is a finite implication about circuit size and advantage.
The number 128 specifies the GSW gate budget only. -/
theorem family {ε : ℝ} (hl : Ordinary index (fresh index) 8192 (2^227) ε) :
    Operational.Correct index (fresh index) ∧
    (∀ A : StoredAdversary (native index) (dimension index) (publicSamples index),
      TwoStage.Bounded index A (2^128) →
        bias index (fresh index) A ≤ ε + 1 / 2^643) ∧
    (∀ F : ViewObserver index, Mixture (StoredParity.Circuit.wires index) F (2^128) →
      advantage (native index) (dimension index) (publicSamples index) (fresh index) F ≤
        2*ε + 1 / 2^643) :=
  ConcreteBudget.family index check hl

end

section

/-- Use any desired success cutoff with the same gate budget. -/
theorem success {ε target : ℝ} (hl : Ordinary index (fresh index) 8192 (2^227) ε)
    (ht : ε + 1 / 2^643 ≤ target)
    (A : StoredAdversary (native index) (dimension index) (publicSamples index))
    (ha : TwoStage.Bounded index A (2^128)) :
    (Pr[= true | GSWMasking.operationalGame (native index) (fresh index) A]).toReal ≤
      1/2 + target := by
  have h := (family hl).2.1 A ha
  unfold FiniteBlock.bias at h
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (h.trans ht))

end

/-! ## Storage required by this gate condition -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "pub" => publicSamples k
variable (χ : ProbComp (ZMod (modulus k)))

/-- A count in the existing fixed-width representation. -/
theorem key_lower : 8*(k+1)^19 ≤ keyBits k := by
  have hh : N * (N * W) ≤ count k :=
    (Nat.mul_le_mul_left N (Nat.mul_le_mul_right W (Nat.le_succ N))).trans
      (Nat.le_add_left _ pub)
  have hu : N * (N*(N*W))*W ≤ keyBits k :=
    Nat.mul_le_mul_right W (Nat.mul_le_mul (Nat.le_succ N) hh)
  refine le_trans (le_of_eq ?_) hu
  rw [StoredParity.Circuit.Correction.Worst.Padding.dim_formula]
  unfold width scale
  ring

variable {d t z : ℕ}

/-- A lower bound specific to this sufficient unread-coordinate check.
It places no lower bound on the size of other GSW constructions. -/
theorem storage (hc : Check k d (2^128) t z) : 2^167 < keyBits k := by
  have hh : 407 ≤ k+1 := by
    by_contra! h
    have hi := hc.inner
    have hu := Nat.pow_le_pow_left (show k+1 ≤ 406 by omega) 15
    have hn : 406^15 ≤ (2*2^128+3)*(2*1) := by decide +kernel
    exact hc.gates.not_ge (hu.trans (hn.trans
      (Nat.mul_le_mul_left _ (show 2*1 ≤ 2*d by omega))))
  exact lt_of_lt_of_le (by decide +kernel : 2^167 < 8*407^19)
    ((Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hh 19)).trans (key_lower k))

theorem least (hc : Check k 8192 (2^128) t z) : index ≤ k := by
  by_contra! h
  have hu := Nat.pow_le_pow_left (show k+1 ≤ 741 by unfold index at h; omega) 15
  exact hc.gates.not_ge (hu.trans (by decide +kernel : 741^15 ≤ (2*2^128+3)*(2*8192)))

theorem storage_8192 (hc : Check k 8192 (2^128) t z) : 2^184 < keyBits k := by
  have hh : 742 ≤ k+1 := Nat.succ_le_succ (least k hc)
  exact lt_of_lt_of_le (by decide +kernel : 2^184 < 8*742^19)
    ((Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hh 19)).trans (key_lower k))

end

end FormalProof4FHE.LWE.GSWOneCircular.Gate128
