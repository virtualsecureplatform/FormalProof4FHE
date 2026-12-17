import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanHard

/-! # Exact laws of the exposed-secret test -/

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

open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block
variable {r : ℕ}
local notation "D" => r
local notation "H" => Prediction.Bits (D)
local notation "L" => Prediction.Bits (N-D)
local notation "Z" => batch (modulus k) D M W
local notation "T" => BatchTranscript R D M
local notation "J" => Masks (modulus k) (N-D) M
variable (e : Fin r ⊕ Fin (dimension k - r) ≃ Fin (dimension k))
variable (O : Prediction.Bits (dimension k - r) → View k → Bool)

noncomputable def observed := expectation (source k) fun x ↦
  if O (disclose k e x.1) (save x.2) then (1:ℝ) else 0

noncomputable def idealRate :=
  𝔼 b : L, 𝔼 X : Batch k, if O b (save X) then (1:ℝ) else 0

theorem trial_law :
    |observed k e O - idealRate k O| = LearningWithErrors.realAdvantage
      (binary r M (fresh k)) (trial k e O) := by
  let K := fun s (X : Batch k) ↦ (pure (O (disclose k e s) (save X)) : ProbComp Bool)
  have hr := Prefix.realWith e (fresh k) K (fun a b ↦ by
    simp only [K,disclose,Equiv.symm_apply_apply])
  have hu := Prefix.uniformWith e (fresh k) K
  rw [show trial k e O = Prefix.padWith e K from rfl,advantage_eq_boolDistAdvantage,ProbComp.boolDistAdvantage,
    probOutput_congr rfl hr,probOutput_congr rfl hu,PartialSearch.event,PartialSearch.event]
  simp only [observed,source,idealRate,PartialSearch.event,K,disclose,Equiv.symm_apply_apply,
    probOutput_pure,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  simp [apply_ite ENNReal.toReal]
  rfl

theorem exposed_secure {dim : ℕ → ℕ} (hl : Hard dim) (P : Polynomial ℕ)
    (E : ∀ i, Order (dim i) i) (F : ∀ i, PublicTest (dim i) i)
    (hf : ∀ i b, Builds (StoredParity.Circuit.wires i) {F i b} (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal |observed i (E i) (F i) - idealRate i (F i)|) := by
  simp_rw [trial_law]
  exact hard_trial hl P E F hf

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
