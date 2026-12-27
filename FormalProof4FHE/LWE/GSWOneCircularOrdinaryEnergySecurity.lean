import FormalProof4FHE.LWE.GSWOneCircularOrdinaryMixSecurity
import FormalProof4FHE.LWE.GSWOneCircularPairedAverageBound

/-! # Ordinary zero tests with small squared error or sparse exceptions under each mask -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OrdinaryEnergy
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
open OrdinaryRank (change response representation budget)
open NativeProtocol (Approx)
open HelperEntropy (mean_square)

/-! ## Squared error after averaging the masks at a fixed source and projection -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Half" => (1/2:ℝ)^k

local notation "Bound" => OppositePlant.Room k
local notation "Cap" => OppositePlant.allowance k
local notation "flip" => negate (dimension k)
local notation "Table" => Bits (dimension k) → PlantedMasks.Mask k → ℝ
local notation "K" => (Fintype.card (HelperEntropy.Image k) : ℝ)
local notation "Rows" => Fin (dimension k) → HelperEntropy.Image k
local notation "rankCap" => 2^OrdinaryRank.budget k
local notation "cost" => Fintype.card (Fin (dimension k) × Bool)

theorem diagonal_energy (s : Ks) (J : Ks → (Rows) → ℝ) {r : ℕ}
    (h : (𝔼 C, ∑ t, J t C ^ 2) ≤ (r:ℝ)) :
    (∑ t, (delta s t (J t)) ^ 2) ≤ (r:ℝ) * K := by
  have hh (t : Ks) : (delta s t (J t))^2 ≤ K * 𝔼 C, (J t C)^2 :=
    (Finset.single_le_sum (f := fun u ↦ (delta s u (J t))^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ t)).trans (PairedAverage.energy s (J t))
  refine (Finset.sum_le_sum (s := Finset.univ) (fun t _ ↦ hh t)).trans ?_
  rw [← Finset.mul_sum,← Finset.expect_sum_comm,mul_comm K]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem constant (s t : Ks) (F : (Rows) → ℝ) (v : ℝ) :
    delta s t (fun C ↦ F C - v) = delta s t F := by
  simp only [delta,Finset.expect_sub_distrib,Fintype.expect_const,sub_sub_sub_cancel_right]

theorem centered (T : Table) (v : Ks → Ks → ℝ) {r : ℕ}
    (h : ∀ s, (𝔼 C, ∑ t, (response k T s t C - v s t)^2) ≤ (r:ℝ)) :
    (bias k T)^2 ≤ cost * ((r:ℝ) * K) / Fintype.card (Ks) := by
  rw [representation]
  refine (resample_square _ _).trans (FiberPlant.sum_bound _ _ (by positivity) _ fun s ↦ ?_)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ ↦ sq_nonneg _)).trans ?_
  rw [Equiv.sum_comp flip (fun t ↦ (change k T s t)^2)]
  have he := diagonal_energy k s (fun t C ↦ response k T s t C - v s t) (h s)
  simpa only [constant,change] using he

theorem centered_bound (hb : Bound) (hc : cost * rankCap ≤ 2^Cap)
    (T : Table) (v : Ks → Ks → ℝ)
    (h : ∀ s, (𝔼 C, ∑ t, (response k T s t C - v s t)^2) ≤ (rankCap:ℕ)) :
    |bias k T| ≤ Half := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  exact (centered k T v h).trans (FiberPlant.cost k hb _ _ hc)

theorem direct (T : Table) {r : ℕ} (h : ∀ A, (∑ t, T t A ^ 2) ≤ (r:ℝ))
    (s : Ks) : (𝔼 C, ∑ t, response k T s t C ^ 2) ≤ (r:ℝ) := by
  refine Finset.expect_le Finset.univ_nonempty fun C _ ↦ ?_
  refine le_trans (Finset.sum_le_sum fun t _ ↦ mean_square (seeds k)
    (fun x ↦ T t (mask k (Matrix.of C) x + selected k s))) ?_
  have ht := (Span.mono_E (seeds k) fun x ↦
    h (mask k (Matrix.of C) x + selected k s)).trans_eq (expectation_const _ _)
  refine le_trans ?_ ht
  simp only [expectation,Finset.mul_sum]
  exact Finset.sum_comm.le

end

/-! ## Finite approximation bounds allowing exceptions depending on the mask -/

section

variable (k : ℕ)
local notation "Mask" => PlantedMasks.Mask k
local notation "Half" => (1/2:ℝ)^k

local notation "Bound" => OppositePlant.Room k
local notation "Cap" => OppositePlant.allowance k
local notation "Table" => Bits (dimension k) → PlantedMasks.Mask k → ℝ
local notation "rankCap" => 2^OrdinaryRank.budget k
local notation "cost" => Fintype.card (Fin (dimension k) × Bool)

theorem linear (T V : Table) :
    bias k (fun t A ↦ T t A - V t A) = bias k T - bias k V := by
  simp only [OrdinaryTest.bias,entered,free,resample,SquaredBias.expectation_sub,
    Finset.expect_sub_distrib]
  exact sub_sub_sub_comm _ _ _ _

theorem error (hb : Bound) (hc : cost * rankCap ≤ 2^Cap)
    (T V : Table) (h : ∀ A, (∑ t, (T t A - V t A)^2) ≤ (rankCap:ℕ)) :
    |bias k T - bias k V| ≤ Half := by
  rw [← linear]
  refine centered_bound k hb hc _ (fun _ _ ↦ 0) fun s ↦ ?_
  simp only [sub_zero]
  exact direct k (fun t A ↦ T t A - V t A) h s

theorem robust (hb : Bound) (hc : cost * rankCap ≤ 2^Cap)
    {T V : Table} {η : ℝ} (hv : Approx V rankCap η)
    (h : ∀ A, (∑ t, (T t A - V t A)^2) ≤ (rankCap:ℕ)) :
    |bias k T| ≤ Half + (Half + (η + η)) := by
  refine le_trans (b := |bias k T - bias k V| + |bias k V|) ?_
    (add_le_add (error k hb hc T V h) (OrdinaryMix.approximate k hb hc hv))
  simpa only [sub_add_cancel] using abs_add_le (bias k T - bias k V) (bias k V)

theorem few (T V : Table) (hu : ∀ t A, |T t A - V t A| ≤ 1)
    (h : ∀ A, (Finset.univ.filter fun t ↦ T t A ≠ V t A).card ≤ rankCap) (A : Mask) :
    (∑ t, (T t A - V t A)^2) ≤ (rankCap:ℕ) := by
  refine le_trans ?_ (Nat.cast_le.mpr (h A))
  rw [← Finset.sum_boole]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  split
  · simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hu t A) 2
  next he => rw [sub_eq_zero.mpr (not_not.mp he)]; norm_num

end

/-! ## From high-rank errors on zero samples to the original fresh game -/

section
local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

variable (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P)

include hl hD

theorem fluctuation
    (h : ∀ᶠ i in atTop, ∃ v : Bits (dimension i) → Bits (dimension i) → ℝ,
      ∀ s, (𝔼 C, ∑ t, (response i (test i (D i)) s t C - v s t)^2) ≤
        (2^OrdinaryRank.budget i:ℕ)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine OrdinaryTest.of_bound hl P D hD
    (negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [OppositePlant.room,OrdinaryRank.size,h] with i hb hc hi
  obtain ⟨v,hv⟩ := hi
  exact ENNReal.ofReal_le_ofReal (centered_bound i hb hc _ v hv)

variable (η : ℕ → ℝ) (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))

include hη

theorem original
    (h : ∀ᶠ i in atTop, ∃ V : Bits (dimension i) → PlantedMasks.Mask i → ℝ,
      Approx V (2^OrdinaryRank.budget i) (η i) ∧
      ∀ A, (∑ t, (test i (D i) t A - V t A)^2) ≤ (2^OrdinaryRank.budget i:ℕ)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  have hp := DiscreteGaussianTail.half_pow_negligible
  refine OrdinaryTest.of_bound hl P D hD (negligible_of_eventuallyLE ?_
    (negligible_ofReal_add hp (negligible_ofReal_add hp (negligible_ofReal_add hη hη))))
  filter_upwards [OppositePlant.room,OrdinaryRank.size,h] with i hb hc hi
  obtain ⟨V,hv,he⟩ := hi
  exact ENNReal.ofReal_le_ofReal (robust i hb hc hv he)

theorem sparse
    (h : ∀ᶠ i in atTop, ∃ V : Bits (dimension i) → PlantedMasks.Mask i → ℝ,
      Approx V (2^OrdinaryRank.budget i) (η i) ∧
      (∀ t A, |test i (D i) t A - V t A| ≤ 1) ∧
      ∀ A, (Finset.univ.filter fun t ↦ test i (D i) t A ≠ V t A).card ≤ 2^OrdinaryRank.budget i) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply original hl P D hD η hη
  filter_upwards [h] with i hi
  obtain ⟨V,hv,hu,he⟩ := hi
  exact ⟨V,hv,few i _ _ hu he⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.OrdinaryEnergy
