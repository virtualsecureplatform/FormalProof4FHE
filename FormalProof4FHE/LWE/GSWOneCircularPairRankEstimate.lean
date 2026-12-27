import FormalProof4FHE.LWE.GSWOneCircularPairTranslationSecurity

/-! # Rank bounds with independent second keys -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairRank
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open PlantedMasks (delta)

open PairTranslation (diff Legal advantageAt)
open OrdinaryRank (diagonal changes changes_rank)
open PlantedMasks (total_energy)

/-! ## The rank after fixing an independent second key -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Half" => (1/2:ℝ)^k
local notation "Bound" => OppositePlant.Room k
local notation "Cap" => OppositePlant.allowance k
local notation "K" => (Fintype.card (HelperEntropy.Image k) : ℝ)
local notation "Rows" => Fin (dimension k) → HelperEntropy.Image k
local notation "idx" => atRoot k

local notation "Tests" => Bits (dimension k) → HelperEntropy.Observation k → ℝ

noncomputable def table (hk : idx ≤ k) (t : Ks) (T : Tests) (s : Ks) (C : Rows) :=
  expectation (PairTranslation.law k hk t C) (T s)

noncomputable def change (hk : idx ≤ k) (t : Ks) (T : Tests) (s : Ks) :=
  delta t s (table k hk t T s)

noncomputable def cost (hk : idx ≤ k) (t : Ks) (T : Tests) :=
  (changes t (table k hk t T)).rank

theorem rank_le (hk : idx ≤ k) (t : Ks) (T : Tests) :
    cost k hk t T ≤ (Matrix.of T).rank :=
  (changes_rank t _).trans (OrdinaryRank.compose_rank T _)

theorem energy (hk : idx ≤ k) (t : Ks) (T : Tests) (h : ∀ s X, |T s X| ≤ 1) :
    (∑ s, change k hk t T s ^ 2) ≤ cost k hk t T * K :=
  diagonal (changes t (table k hk t T))
    (fun s ↦ total_energy t (table k hk t T s) fun _ ↦ OrdinaryRank.unit _ _ (h s))

theorem mean (hk : idx ≤ k) (hr : Bound) (t : Ks) (T : Tests)
    (h : ∀ s X, |T s X| ≤ 1) (hc : cost k hk t T ≤ 2^Cap) :
    (𝔼 s, |change k hk t T s|) ≤ Half := by
  apply le_of_sq_le_sq _ (by positivity)
  have hh := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Ks ↦ (1:ℝ))
    (fun s ↦ |change k hk t T s|)
  simp only [one_mul,one_pow,sq_abs,Finset.expect_const Finset.univ_nonempty] at hh
  refine hh.trans ?_
  rw [Fintype.expect_eq_sum_div_card]
  have he := FiberPlant.cost k hr 1 (cost k hk t T) (by simpa using hc)
  rw [Nat.cast_one,one_mul] at he
  exact (div_le_div_of_nonneg_right (energy k hk t T h) (by positivity)).trans he

end

/-! ## Choosing translations separately for each second key -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Half" => (1/2:ℝ)^k
local notation "Bound" => OppositePlant.Room k
local notation "Cap" => OppositePlant.allowance k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "idx" => atRoot k

local notation "family" => Bits (dimension k) → ViewObserver k
local notation "offers" => Bits (dimension k) → Bits (dimension k) → HelperEntropy.Observation k

noncomputable def tests (D : family) (Z : offers) (t s : Ks) :=
  PairTranslation.read k (Z s t) (D s)

def Covered (hk : idx ≤ k) (D : family) :=
  ∃ (J : Type) (_ : Fintype J), Fintype.card J ≤ 2^Cap ∧
    ∃ (z : Ks → J → Obs) (a : Ks → Ks → J),
      (∀ s t, Legal k s (z s (a s t))) ∧
      ∀ t, cost k hk t (tests k D (fun s u ↦ z s (a s u)) t) ≤ 2^Cap

theorem changes_small (hk : idx ≤ k) (hr : Bound) (D : family) (Z : offers)
    (hc : ∀ t, cost k hk t (tests k D Z t) ≤ 2^Cap) :
    (𝔼 s, 𝔼 t, |diff k hk s t (Z s t) (D s)|) ≤ Half := by
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun t _ ↦ ?_
  exact mean k hk hr t (tests k D Z t) (fun _ ↦ PairTranslation.unit k _ _) (hc t)

theorem singleton (hk : idx ≤ k) (D : family) (z : Ks → Obs)
    (h : ∀ s, Legal k s (z s))
    (hc : (Matrix.of (fun s ↦ PairTranslation.read k (z s) (D s))).rank ≤ 2^Cap) :
    Covered k hk D := by
  refine ⟨Unit,inferInstance,by simp; exact Nat.one_le_two_pow,
    fun s _ ↦ z s,fun _ _ ↦ (),fun s _ ↦ h s,fun t ↦ ?_⟩
  exact (rank_le k hk t (fun s ↦ PairTranslation.read k (z s) (D s))).trans hc

theorem admits (hk : idx ≤ k) (hr : Bound) (D : offer)
    (hc : Covered k hk (fun _ ↦ D)) : PairTranslation.Admits k hk D Half := by
  obtain ⟨J,_,hj,z,a,hz,hh⟩ := hc
  exact ⟨J,_,hj,z,a,hz,changes_small k hk hr (fun _ ↦ D) (fun s t ↦ z s (a s t)) hh⟩

theorem absolute (hk : idx ≤ k) (D : family) (Z : offers) :
    (𝔼 s, |advantageAt k s (D s)|) ≤
      (𝔼 s, 𝔼 t, |advantageAt k s (D s) - diff k hk s t (Z s t) (D s)|) +
      𝔼 s, 𝔼 t, |diff k hk s t (Z s t) (D s)| := by
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [← Finset.expect_add_distrib]
  refine Finset.le_expect Finset.univ_nonempty fun t _ ↦ ?_
  simpa only [sub_zero] using abs_sub_le (advantageAt k s (D s)) (diff k hk s t (Z s t) (D s)) 0

end

end FormalProof4FHE.LWE.GSWOneCircular.PairRank
