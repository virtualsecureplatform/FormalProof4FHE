import FormalProof4FHE.LWE.GSWOneCircularFiniteWorkSecurity

/-! # Reusable GSW at a fixed budget of 2^128 gates from ordinary binary LWE -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.Reusable128
open OracleComp
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit GSWStoredSecurityView
open GSWQuadraticPreimageGSW (StoredAdversary)
open FiniteBlock (Ordinary)
open ThinBatch (localCost)
open ConcreteBudget (keyBits)
open FiniteWork (Check charge)

/-! ## Checking the tight block condition at a fixed gate budget -/

section

/-- The least index for this block criterion at dimension 8192 and
the specified GSW gate budget. No LWE advantage is inferred from it. -/
def index := 645

theorem check : Check index 8192 (2^128) 549 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  exact ⟨13733228507,by decide +kernel,by decide +kernel⟩

theorem layout :
    dimension index = 225005215861952 ∧ width index = 417316 ∧
    publicSamples index = 93898276662646779439 ∧
    count index = 21127602009544222050446420185004335 ∧
    2^180 < keyBits index ∧ keyBits index < 2^181 := by
  decide +kernel

theorem sampler :
    modulus index = 2^417316 ∧ wideRadius index = 2^416670 ∧ retries index = 417316 := by
  refine ⟨?_,?_,by decide +kernel⟩
  · unfold modulus
    rw [show scale index ^ 2 = 417316 by decide +kernel]
  · unfold wideRadius weight radius
    rw [← pow_add]
    exact congrArg (fun n : ℕ ↦ (2:ℕ)^n) (by decide +kernel)

theorem costs :
    charge index 8192 (2^128) ≤ 2^167 ∧ localCost index (2^128) ≤ 2^147 := by
  decide +kernel

theorem correct : Operational.Correct index (fresh index) := FiniteWork.correct index check

theorem least {k : ℕ} (h : NativeSize.Limit k 8192 (2^128+1)) : index ≤ k := by
  by_contra! hh
  have hu := FiniteWork.size k (by decide : 0 < 8192) h
  rw [StoredParity.Circuit.Correction.Worst.Padding.dim_formula] at hu
  have hm : k+1 ≤ 645 := by unfold index at hh; omega
  have hn := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hm 5)) 3
  exact hu.not_ge (hn.trans (by decide +kernel))

theorem storage {k : ℕ} (h : NativeSize.Limit k 8192 (2^128+1)) : 2^180 < keyBits k := by
  have hm : 646 ≤ k+1 := Nat.succ_le_succ (least h)
  exact lt_of_lt_of_le (by decide +kernel : 2^180 < 8*646^19)
    ((Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hm 19)).trans (Gate128.key_lower k))

end

/-! ## Operational winning probability and normalized advantage -/

section
local notation "g" => native index
local notation "N" => dimension index
local notation "pub" => publicSamples index
local notation "S" => StoredParity.Circuit.wires index
local notation "Attack" => StoredAdversary (native index) (dimension index) (publicSamples index)
local notation "D" => fresh index
variable {ε : ℝ}

/-- Probability of guessing the hidden bit in the actual key-generation
and public encryption experiment. -/
noncomputable def win (A : Attack) :=
  (Pr[= true | GSWMasking.operationalGame g D A]).toReal

/-- The LWE premise is for one ordinary table with binary secret, the
given error law and no auxiliary information. The GSW budget is a bound
on two-input Boolean gates. Correctness applies to arbitrary circuits. -/
theorem family (hl : Ordinary index D 8192 (2^167) ε) :
    Operational.Correct index D ∧
    (∀ A : Attack, TwoStage.Bounded index A (2^128) → |win A - 1/2| ≤ ε + 1 / 2^549) ∧
    (∀ F : ViewObserver index, Mixture S F (2^128) →
      advantage g N pub D F ≤ 2*ε + 1 / 2^549) :=
  FiniteWork.family index check costs.1 hl

/-- The stored comparison by itself needs less work at the LWE endpoint. -/
theorem stored (hl : Ordinary index D 8192 (2^147) ε)
    (F : ViewObserver index) (hf : Mixture S F (2^128)) :
    advantage g N pub D F ≤ 2*ε + 1 / 2^549 :=
  FiniteWork.stored index check costs.2 hl F hf

theorem success (hl : Ordinary index D 8192 (2^167) ε)
    (A : Attack) (ha : TwoStage.Bounded index A (2^128)) :
    win A ≤ 1/2 + (ε + 1 / 2^549) :=
  sub_le_iff_le_add'.mp ((le_abs_self _).trans ((family hl).2.1 A ha))

/-- For a chosen normalized IND-CPA advantage threshold, an explicit
sufficient ordinary LWE bound for all adversaries within the gate cap. -/
theorem normalized {target : ℝ} (hl : Ordinary index D 8192 (2^167) ε)
    (ht : 2 * (ε + 1 / 2^549) ≤ target)
    (A : Attack) (ha : TwoStage.Bounded index A (2^128)) :
    |2 * win A - 1| ≤ target := by
  have he (x : ℝ) : 2*x - 1 = 2*(x - 1/2) := by ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left ((family hl).2.1 A ha) (by norm_num : (0:ℝ) ≤ 2)).trans ht

end

end FormalProof4FHE.LWE.GSWOneCircular.Reusable128
