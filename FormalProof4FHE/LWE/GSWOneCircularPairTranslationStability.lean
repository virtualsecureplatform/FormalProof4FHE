import FormalProof4FHE.LWE.GSWOneCircularPairTranslationExchange

/-! # Absolute control with choices depending on two keys -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairTranslation
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open HelperEntropy (resample)
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open Extrapolate (score)
open SimultaneousKeys (seeds generate)
open ZeroResponse (projected)
open OppositePlant (plant planted)
open PlantedMasks (delta)

/-! ## Allowing the translation and test to depend on both keys -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Half" => (1/2:ℝ)^k
local notation "Bound" => OppositePlant.Room k
local notation "Cap" => OppositePlant.allowance k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "S" => StoredParity.Circuit.wires k
local notation "idx" => atRoot k

variable {J : Type} [Fintype J]

theorem finite {m : ℕ} {ε δ : ℝ} (hk : idx ≤ k) (hr : Bound)
    (hc : Fintype.card J ≤ 2^Cap) (ht : NativeRounds.Transfer k hk m ε)
    (hu : ∀ (b : Ks → J) (U : J → Obs) (d : J → offer),
      (∀ j, Mixture S (d j) m) → (𝔼 t, |gap k t (U (b t)) (d (b t))|) ≤ δ)
    (z : Ks → J → Obs) (D : Ks → J → offer) (a : Ks → Ks → J) (hd : Fits k D m) :
    (𝔼 s, 𝔼 t, price k hk s t (z s (a s t)) (D s (a s t))) ≤ ε + Half + (ε + δ) := by
  refine (Finset.expect_le_expect fun s _ ↦ Finset.expect_le_expect fun t _ ↦
    costs k hk s t (z s (a s t)) (D s (a s t))).trans ?_
  simp only [Finset.expect_add_distrib]
  refine add_le_add (add_le_add ?_ (plant_cost k hk hr hc z D a)) (add_le_add ?_ ?_)
  · rw [Finset.expect_comm]
    exact Finset.expect_le Finset.univ_nonempty fun t _ ↦
      ht (fun s ↦ z s (a s t)) (fun s ↦ D s (a s t)) (fun s ↦ hd s _)
  · exact Finset.expect_le Finset.univ_nonempty fun s _ ↦
      ht (fun t ↦ z s (a s t)) (fun t ↦ D s (a s t)) (fun t ↦ hd s _)
  exact Finset.expect_le Finset.univ_nonempty fun s _ ↦ hu (a s) (z s) (D s) (hd s)

end

/-! ## An absolute approximation valid for any choice of entry -/

section

theorem stable (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : atRoot i ≤ i) (J : Type) [Fintype J],
        Fintype.card J ≤ 2^OppositePlant.allowance i →
        ∀ (z : Bits (dimension i) → J → HelperEntropy.Observation i)
          (D : Bits (dimension i) → J → ViewObserver i)
          (a : Bits (dimension i) → Bits (dimension i) → J), Fits i D (P.eval i) →
          (𝔼 s, 𝔼 t, price i hk s t (z s (a s t)) (D s (a s t))) ≤ ε i := by
  obtain ⟨ε,hε,ht⟩ := NativeAux.transfer hl P
  obtain ⟨δ,hδ,hu⟩ := NativeHints.stored_bound hl P
  refine ⟨_,negligible_ofReal_add
    (negligible_ofReal_add hε DiscreteGaussianTail.half_pow_negligible)
    (negligible_ofReal_add hε hδ),?_⟩
  filter_upwards [ht,hu,OppositePlant.room] with i hi hj hr
  intro hk J _ hc
  exact finite i hk hr hc (hi hk) (hj J (fits i hr hc))

end

end FormalProof4FHE.LWE.GSWOneCircular.PairTranslation
