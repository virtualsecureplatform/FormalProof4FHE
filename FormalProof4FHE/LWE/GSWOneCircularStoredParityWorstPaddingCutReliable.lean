import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutProbeFamily

/-! # From weak sound membership to reliable decoding at any polynomial precision -/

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



noncomputable def reliableCost (J R U : Polynomial ℕ) :=
  columnProbeCost (boostCost (columnProbeCost J (probeCount R)) (8*U*R)) (probeCount U)

theorem reliable_decoding (J R U Q : Polynomial ℕ) :
    ∀ᶠ i in atTop, ∀ F : System i → Bool,
      Builds (systemWires i) {F} (J.eval i) →
      soundTest i F ((largeRadius Q (8*U*R)).eval i) →
      1 ≤ ((R.eval i : ℕ):ℝ) * (1 - maskLoss i F ((largeRadius Q (8*U*R)).eval i)) →
      ∃ g : System i → Secret i,
        (∀ o, Builds (systemWires i) {fun X ↦ g X o} ((reliableCost J R U).eval i)) ∧
        ((U.eval i : ℕ):ℝ) * equationRisk i g (Q.eval i) ≤ 1 := by
  filter_upwards [eventually_ge_atTop 3,probe_eventually R,probe_eventually U,
    radius_eventually (largeRadius Q (8*U*R)),radius_eventually Q] with i hk hr hu hb hq
  intro F hF hf hs
  rw [large_radius_eval] at hb hf hs
  have hl : 4*(2*((U.eval i : ℕ):ℝ))*((R.eval i : ℕ):ℝ) ≤
      ((((8*U*R : Polynomial ℕ).eval i : ℕ):ℝ)+1) := by
    simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat]
    linarith
  obtain ⟨G,hG,hg,hm⟩ := amplify_fraction i hk J (8*U*R) (probeCount R) (Q.eval i)
    hb hr.1 F hF hf _ _ (Nat.cast_nonneg _) (by positivity) hs hr.2 hl
  refine ⟨_,column_probe_gates i (by omega) G _ (probeCount U) hG,?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left (mask_probe_bound i _ _ G hk hq hu.1 hg)
    (Nat.cast_nonneg _))
  linarith only [hm,hu.2]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
