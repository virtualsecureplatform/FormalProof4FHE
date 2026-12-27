import FormalProof4FHE.LWE.GSWOneCircularOrdinaryRankEstimate

/-! # Full fresh-key security from the rank of ordinary zero tests -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OrdinaryRank
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open HelperEntropy (resample force resample_square)
open OrdinaryTest (selected entered free bias test)
open ZeroResponse (mask)
open SimultaneousKeys (seeds)
open SameResponse (negate)
open OppositePlant (plant)
open NativeSpan (mass applyRow matrix_kernel)
open PlantedMasks (delta pulse pulse_mean total_energy)

/-! ## An absolute bound from the rank of the conditional change -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Half" => (1/2:ℝ)^k

local notation "Bound" => OppositePlant.Room k
local notation "Cap" => OppositePlant.allowance k
local notation "Anchor" => (Fin (dimension k) × Bool)
local notation "flip" => negate (dimension k)
local notation "Table" => Bits (dimension k) → PlantedMasks.Mask k → ℝ
local notation "K" => (Fintype.card (HelperEntropy.Image k) : ℝ)

noncomputable def priceAt (T : Table) (s : Ks) := (changes s (response k T s)).rank

theorem at_le (T : Table) (s : Ks) :
    priceAt k T s ≤ (Matrix.of T).rank :=
  (changes_rank s _).trans (response_rank k T s)

theorem all_changes (T : Table) (h : ∀ t A, |T t A| ≤ 1) (s : Ks) :
    (∑ t, change k T s t ^ 2) ≤ priceAt k T s * K :=
  diagonal (changes s (response k T s))
    (fun t ↦ total_energy s (response k T s t) (unit_response k T h s t))

theorem finite (T : Table) (h : ∀ t A, |T t A| ≤ 1) {r : ℕ}
    (hr : ∀ s, priceAt k T s ≤ r) :
    (bias k T)^2 ≤
      Fintype.card (Anchor) * ((r:ℝ) * K) / Fintype.card (Ks) := by
  rw [representation]
  refine (resample_square _ _).trans (FiberPlant.sum_bound _ _ (by positivity) _ fun s ↦ ?_)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ ↦ sq_nonneg _)).trans ?_
  rw [Equiv.sum_comp flip (fun t ↦ (change k T s t)^2)]
  exact (all_changes k T h s).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr s)) (by positivity))

def budget (i : ℕ) := OppositePlant.allowance i - i

theorem full_rate (b : ℕ) : ∀ᶠ i in atTop, b * (dimension i - budget i) ≤ dimension i := by
  filter_upwards [HelperEntropy.projection_space (2*b)] with i hi
  have hn : dimension i - budget i ≤
      2*(NativeAux.bits i + (2*i+1)) := by unfold budget OppositePlant.allowance; omega
  refine (Nat.mul_le_mul_left b hn).trans ?_
  rw [← mul_assoc,mul_comm b]
  exact hi.trans (by rw [Correction.Worst.Padding.dim_formula i]; omega)

theorem size : ∀ᶠ i in atTop,
    Fintype.card (Fin (dimension i) × Bool) * 2^budget i ≤ 2^OppositePlant.allowance i := by
  filter_upwards [eventually_polynomial_lt (Tangent.Clique.Direct.Flip.Original.size * 2),
      HelperEntropy.half_space] with i hi ht
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  simp only [Polynomial.eval_mul,Tangent.Clique.Direct.Flip.Original.size_eq,Polynomial.eval_ofNat] at hi
  refine (Nat.mul_le_mul_right (2^budget i) hi.le).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold budget OppositePlant.allowance NativeAux.bits
  rw [Correction.Worst.Padding.dim_formula i]
  omega

theorem small (hb : Bound) (hc : Fintype.card (Anchor) * 2^budget k ≤ 2^Cap)
    (T : Table) (h : ∀ t A, |T t A| ≤ 1) (hr : ∀ s, priceAt k T s ≤ 2^budget k) :
    |bias k T| ≤ Half := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  exact (finite k T h hr).trans (FiberPlant.cost k hb _ _ hc)

end

/-! ## Full fresh-key security with a rank condition solely on the zero test -/

section

local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

theorem projected (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hr : ∀ᶠ i in atTop, ∀ s, priceAt i (test i (D i)) s ≤ 2^budget i) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine OrdinaryTest.of_bound hl P D hD
    (negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [OppositePlant.room,size,hr] with i hb hc hi
  exact ENNReal.ofReal_le_ofReal
    (small i hb hc _ (OrdinaryTest.test_unit i (D i)) hi)

theorem original (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hr : ∀ᶠ i in atTop, (Matrix.of (test i (D i))).rank ≤ 2^budget i) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply projected hl P D hD
  filter_upwards [hr] with i hi
  exact fun s ↦ (at_le i _ s).trans hi

theorem protocol (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hr : ∀ᶠ i in atTop, ∃ l ≤ 2^budget i, Mask.Protocol l (test i (D i))) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply original hl P D hD
  filter_upwards [hr] with i hi
  obtain ⟨l,hc,h⟩ := hi
  exact (NativeProtocol.protocol_rank h).trans hc

end

end FormalProof4FHE.LWE.GSWOneCircular.OrdinaryRank
