import FormalProof4FHE.LWE.GSWOneCircularMaskTranslateRankEstimate

/-! # Full fresh security from single mask-row translations -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskTranslateRank
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open HelperEntropy (resample resample_square)
open OrdinaryTest (selected bias test)
open ZeroResponse (mask)
open SimultaneousKeys (seeds)
open SameResponse (negate)
open PlantedMasks (delta pulse pulse_mean total_energy)

open OrdinaryRank (response representation)
open ResponseEnergy (rate)
open Extrapolate (score)
open NativePublic (rowMask)

/-! ## Bounding the change for each second secret -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Half" => (1/2:ℝ)^k

local notation "Bound" => OppositePlant.Room k
local notation "Cap" => OppositePlant.allowance k
local notation "Anchor" => (Fin (dimension k) × Bool)
local notation "K" => (Fintype.card (HelperEntropy.Image k) : ℝ)

local notation "Dtest" => ViewObserver k

theorem finite (D : Dtest) {r : ℕ} (hr : ∀ y, priceAt k D y ≤ r) :
    (bias k (test k D))^2 ≤
      Fintype.card (Anchor) * ((r:ℝ) * K) / Fintype.card (Ks) := by
  rw [reverse]
  refine (resample_square _ _).trans (FiberPlant.sum_bound _ _ (by positivity) _ fun y ↦ ?_)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ ↦ sq_nonneg _)).trans ?_
  exact (total k D y).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr y)) (by positivity))

theorem small (hb : Bound) (hc : Fintype.card (Anchor) * 2^OrdinaryRank.budget k ≤ 2^Cap)
    (D : Dtest) (hr : ∀ y, priceAt k D y ≤ 2^OrdinaryRank.budget k) :
    |bias k (test k D)| ≤ Half := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  exact (finite k D hr).trans (FiberPlant.cost k hb _ _ hc)

end

/-! ## Full fresh security from rank under single mask-row translations -/

section

local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

theorem projected (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hr : ∀ᶠ i in atTop, ∀ y, priceAt i (D i) y ≤ 2^OrdinaryRank.budget i) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine OrdinaryTest.of_bound hl P D hD
    (negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [OppositePlant.room,OrdinaryRank.size,hr] with i hb hc hi
  exact ENNReal.ofReal_le_ofReal (small i hb hc _ hi)

theorem original (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hr : ∀ᶠ i in atTop, ∀ p, (Matrix.of (rowTest i (D i) p)).rank ≤ 2^OrdinaryRank.budget i) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply projected hl P D hD
  filter_upwards [hr] with i hi
  exact fun y ↦ (price_le i _ y).trans (hi _)

theorem protocol (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hr : ∀ᶠ i in atTop, ∀ p, ∃ l ≤ 2^OrdinaryRank.budget i, Mask.Protocol l (rowTest i (D i) p)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply original hl P D hD
  filter_upwards [hr] with i hi
  intro p
  obtain ⟨l,hc,h⟩ := hi p
  exact (NativeProtocol.protocol_rank h).trans hc

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskTranslateRank
