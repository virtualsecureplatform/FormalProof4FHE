import FormalProof4FHE.LWE.GSWOneCircularPairMarginalMean

/-! # Conditional ranks for the full fresh-key game -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairMarginal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open NativePublic (rowMask row_phase)
open PairTranslation (Legal)
open PairBlend (shifted)

/-! ## Uniform mask shifts and the conditional rank budget -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Cap" => OppositePlant.allowance k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "S" => StoredParity.Circuit.wires k
local notation "idx" => atRoot k

local notation "I" => Fin (dimension k)

local notation "Tests" => Bits (dimension k) → HelperEntropy.Observation k → ℝ

theorem uniform_shifts {U : Type} [Fintype U] [Nonempty U]
    (hk : idx ≤ k) {m : ℕ} (D : offer) (hD : Mixture S D m)
    (z : U → Ks → Obs) (hz : ∀ u s, Legal k s (z u s)) (T : Tests)
    (he : ∀ s X, (𝔼 u, shifted k D (z u) s X) = T s X)
    (hr : ∀ t, PairRank.cost k hk t T ≤ 2^Cap) :
    PairBlend.Admits k hk m (fun s _ ↦ PairTranslation.advantageAt k s D) := by
  let w := fun _ : U ↦ (Fintype.card U : ℝ)⁻¹
  have hs : ∑ u, w u = 1 := by
    simp only [w,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have hm : PairBlend.blend k w (fun u ↦ shifted k D (z u)) = T := by
    funext s X
    rw [← he,PairBlend.blend,Fintype.expect_eq_sum_div_card]
    simp only [w,← Finset.mul_sum,div_eq_inv_mul]
  exact PairBlend.from_shifts k hk D hD w (fun _ ↦ by unfold w; positivity) hs z hz
    (by rw [hm]; exact hr)

theorem admissible (hk : idx ≤ k) {m : ℕ} (D : offer) (hD : Mixture S D m) (p : I)
    (hr : (Matrix.of (means k D p)).rank ≤ 2^Cap) :
    PairBlend.Admits k hk m (fun s _ ↦ PairTranslation.advantageAt k s D) :=
  uniform_shifts k hk D hD (shift k p) (legal k p) (means k D p)
    (uniform k D p) (fun t ↦ (PairRank.rank_le k hk t _).trans hr)

end

/-! ## Fresh-key security via the ranks of the two conditional means -/

section

local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

theorem original (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hr : ∀ᶠ i in atTop, ∃ p,
      (Matrix.of (means i (D i) p)).rank ≤ 2^OppositePlant.allowance i) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply PairBlend.source hl P P D hD
  filter_upwards [hr] with i hi
  obtain ⟨p,hp⟩ := hi
  exact fun hk ↦ admissible i hk (D i) (hD i) p hp

theorem separate (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hr : ∀ᶠ i in atTop, ∃ p, (Matrix.of (second i (D i) p)).rank +
      (Matrix.of (first i (D i) p)).rank ≤ 2^OppositePlant.allowance i) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply original hl P D hD
  filter_upwards [hr] with i hi
  obtain ⟨p,hp⟩ := hi
  exact ⟨p,(rank_le i (D i) p).trans hp⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.PairMarginal
