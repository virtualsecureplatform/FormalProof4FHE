import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanRead

/-! # The top Boolean coefficient of the verified response -/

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

noncomputable def topBit (v : V) (j : Fin N) :=
  sweep (fun a ↦ step k (Point.orient k) (Point.gate k f) v a j)

theorem top_value (hk : 2 ≤ k) (x : Sample k) (hx : x ∈ support (source k))
    (hs : Point.Sound k x) :
    topBit k f (save x.2) =
      if step k (Point.orient k) f (save x.2) x.1 = x.1 then x.1 else origin N := by
  funext j
  unfold topBit
  split
  next h =>
    refine Eq.trans ?_ (sweep_single x.1 (x.1 j))
    apply congrArg sweep
    funext a
    rw [Point.pointwise k hk f x hx hs a]
    by_cases ha : a = x.1 <;> simp [ha,h,origin]
  next h =>
    simp only [Point.pointwise k hk f x hx hs,h,and_false,ite_false,origin,sweep_zero]

noncomputable def discrepancy (g : Guess k) :=
  expectation (source k) fun x ↦ if topBit k f (save x.2) = g (save x.2) then (0:ℝ) else 1

variable (F : ∀ i, Guess i)

theorem error_upper (hk : 2 ≤ k) :
    discrepancy k (F k) (fun _ ↦ origin N) ≤ (1/2:ℝ)^k + wins k (F k) := by
  apply le_trans _ (add_le_add (Point.sound k hk) le_rfl)
  rw [Correction.Affine.Digits.Feedback.fixed k (Point.orient k) F,discrepancy,← expectation_add]
  unfold expectation
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x ∈ support (source k)
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    unfold Point.bad Correction.Affine.Digits.Feedback.center
    by_cases hs : Point.Sound k x
    · rw [top_value k _ hk x hx hs,ite_eq_left hs]
      split_ifs <;> norm_num
      contradiction
    rw [ite_eq_right hs]
    split_ifs <;> norm_num
  simp [probOutput_eq_zero_of_not_mem_support hx]

theorem win_upper (hk : 2 ≤ k) (g : Guess k) :
    wins k (F k) ≤ (1/2:ℝ)^k + (Plain.chance k g + discrepancy k (F k) g) := by
  have he : Plain.chance k g =
      expectation (source k) (fun x ↦ if g (save x.2) = x.1 then (1:ℝ) else 0) := by
    unfold Plain.chance Plain.score source
    apply congrArg (expectation _)
    funext x
    rw [Correction.output]
  apply le_trans _ (add_le_add (Point.sound k hk) le_rfl)
  rw [Correction.Affine.Digits.Feedback.fixed k (Point.orient k) F,he,discrepancy,← expectation_add,← expectation_add]
  unfold expectation
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x ∈ support (source k)
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    unfold Point.bad Correction.Affine.Digits.Feedback.center
    by_cases hs : Point.Sound k x
    · rw [top_value k _ hk x hx hs,ite_eq_left hs]
      split
      next =>
        by_cases hg : g (save x.2) = x.1
        · simp [hg]
        simp [hg,Ne.symm hg]
      split_ifs <;> norm_num
    rw [ite_eq_right hs]
    split_ifs <;> norm_num
  simp [probOutput_eq_zero_of_not_mem_support hx]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
