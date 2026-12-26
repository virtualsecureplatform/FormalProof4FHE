import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutReliable

/-! # Equivalent circuit lower bounds for quadratic consistency and recovery -/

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



/-- The constant-error lower bound used in circular_of_equations. -/
def DecoderBarrier : Prop :=
  ∀ J : Polynomial ℕ, ∃ Q : Polynomial ℕ,
    ∀ᶠ i in atTop, ∀ g : System i → Secret i,
      (∀ o, Builds (systemWires i) {fun X ↦ g X o} (J.eval i)) →
      (1/2:ℝ) ≤ equationRisk i g (Q.eval i)

/-- The radius may depend on both the gate bound and the success threshold. -/
def RareMembership : Prop :=
  ∀ J R : Polynomial ℕ, ∃ B : Polynomial ℕ,
    ∀ᶠ i in atTop, ∀ F : System i → Bool,
      Builds (systemWires i) {F} (J.eval i) → soundTest i F (B.eval i) →
      ((R.eval i : ℕ):ℝ) * (1 - maskLoss i F (B.eval i)) < 1

def MembershipBarrier : Prop :=
  ∀ J : Polynomial ℕ, ∃ Q : Polynomial ℕ,
    ∀ᶠ i in atTop, ∀ F : System i → Bool,
      Builds (systemWires i) {F} (J.eval i) → soundTest i F (Q.eval i) →
      (1/2:ℝ) ≤ maskLoss i F (Q.eval i)

theorem accepts_mask_bound (g : System k → Secret k) (b : ℕ) :
    maskLoss k (accepts k g b) b ≤ equationRisk k g b := by
  apply Finset.expect_le_expect
  intro A _
  by_cases h : decodes k g b A
  · rw [ite_eq_left h,ite_eq_left (mask_exact_of_decode k g A b h b le_rfl)]
  rw [ite_eq_right h]
  split <;> norm_num

theorem rare_of_decoder (h : DecoderBarrier) : RareMembership := by
  intro J R
  obtain ⟨Q,hQ⟩ := h (reliableCost J R 4)
  refine ⟨largeRadius Q (8*4*R),?_⟩
  filter_upwards [hQ,reliable_decoding J R 4 Q] with i hi' hr
  intro F hF hf
  by_contra! hs
  obtain ⟨g,hg,he⟩ := hr F hF hf hs
  norm_num at he
  linarith only [hi' g hg,he]

attribute [local irreducible] maskLoss in
theorem membership_of_rare (h : RareMembership) : MembershipBarrier := by
  intro J
  obtain ⟨Q,hQ⟩ := h J 2
  refine ⟨Q,?_⟩
  filter_upwards [hQ] with i hi'
  intro F hF hf
  have he := hi' F hF hf
  norm_num at he
  linarith only [he]

theorem decoder_of_membership (h : MembershipBarrier) : DecoderBarrier := by
  intro J
  obtain ⟨Q,hQ⟩ := h (testCost J)
  refine ⟨Q,?_⟩
  filter_upwards [hQ,eventually_ge_atTop 1] with i hi' hk
  intro g hg
  exact (hi' _ (accepts_gates i hk g J hg _) (accepts_sound i g _)).trans
    (accepts_mask_bound i g _)

theorem decoder_iff_rare : DecoderBarrier ↔ RareMembership :=
  ⟨rare_of_decoder,fun h ↦ decoder_of_membership (membership_of_rare h)⟩

theorem membership_iff_rare : MembershipBarrier ↔ RareMembership :=
  ⟨fun h ↦ rare_of_decoder (decoder_of_membership h),membership_of_rare⟩

theorem circular_of_membership_barrier (hl : Hard dimension) (h : MembershipBarrier) :
    Circular :=
  circular_of_equations hl (decoder_of_membership h)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
