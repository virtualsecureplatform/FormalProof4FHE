import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutHintCheck

/-! # Equivalence with complete recovery given arbitrary polynomial-range hints -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)



def RareHintRecovery : Prop :=
  ∀ J M R : Polynomial ℕ, ∃ B : Polynomial ℕ,
    ∀ᶠ i in atTop, ∀ g : Fin (M.eval i) → System i → Secret i,
      (∀ a o, Builds (systemWires i) {fun X ↦ g a X o} (J.eval i)) →
      ((R.eval i : ℕ):ℝ) * hintedMass i g (B.eval i) < 1

theorem reliable_without_hints (J M R U Q : Polynomial ℕ) :
    ∀ᶠ i in atTop, ∀ g : Fin (M.eval i) → System i → Secret i,
      (∀ a o, Builds (systemWires i) {fun X ↦ g a X o} (J.eval i)) →
      1 ≤ ((R.eval i : ℕ):ℝ) * hintedMass i g ((largeRadius Q (8*U*R)).eval i) →
      ∃ f : System i → Secret i,
        (∀ o, Builds (systemWires i) {fun X ↦ f X o}
          ((reliableCost (hintCost J M) R U).eval i)) ∧
        ((U.eval i : ℕ):ℝ) * equationRisk i f (Q.eval i) ≤ 1 := by
  filter_upwards [eventually_ge_atTop 1,reliable_decoding (hintCost J M) R U Q] with i hk h
  intro g hg hs
  exact h _ (check_hints_gates i hk J M g hg _) (check_hints_sound i g _)
    (hs.trans (mul_le_mul_of_nonneg_left (check_hints_bound i g _) (Nat.cast_nonneg _)))

attribute [local irreducible] maskLoss hintedMass equationRisk in
theorem decoder_iff_hints : DecoderBarrier ↔ RareHintRecovery := by
  constructor
  · intro h J M R
    obtain ⟨B,hB⟩ := rare_of_decoder h (hintCost J M) R
    refine ⟨B,?_⟩
    filter_upwards [eventually_ge_atTop 1,hB] with i hk hi'
    intro g hg
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (check_hints_bound i g _) (Nat.cast_nonneg _))
      (hi' _ (check_hints_gates i hk J M g hg _) (check_hints_sound i g _))
  intro h J
  obtain ⟨B,hB⟩ := h J 1 2
  refine ⟨B,?_⟩
  filter_upwards [hB] with i hi'
  intro g hg
  have hs := hi' (fun _ ↦ g) (fun _ ↦ hg)
  rw [Polynomial.eval_one,Polynomial.eval_ofNat,Nat.cast_ofNat] at hs
  have he : hintedMass i (fun _ : Fin 1 ↦ g) (B.eval i) = 1 - equationRisk i g (B.eval i) := by
    rw [← decoding_complement]
    unfold hintedMass decodingMass
    apply Finset.expect_congr rfl
    intro A _
    simp [hintedDecodes,decodes]
  rw [he] at hs
  linarith only [hs]

theorem circular_of_rare_hint_recovery (hl : Hard dimension) (h : RareHintRecovery) :
    Circular :=
  circular_of_equations hl (decoder_iff_hints.mpr h)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
