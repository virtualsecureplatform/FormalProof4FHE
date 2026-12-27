import FormalProof4FHE.LWE.GSWOneCircularRowShiftRankEstimate

/-! # A statistical bound at the original two shifts -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RowShiftRank
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open RowAverages (profile deviation part)
open ResponseRank (translates)
open Extrapolate (score)

/-! ## Exact phase profiles of the existing stored key -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)
local notation "offer" => ViewObserver k
local notation "testLaw" => NativeHints.translated k

local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Y" => Affine.Body k

local notation "rowData" => Fin (dimension k) → Affine.Body k

noncomputable def read (D : offer) (A : rowData) (b : Y) :=
  PairBalance.test k D (Matrix.of A,b)

theorem unit (D : offer) (A : rowData) (b : Y) :
    read k D A b ∈ Set.Icc (0:ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg,
    (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one⟩

noncomputable def phase (D : offer) : Ks → Y → ℝ :=
  response (read k D) (fun _ ↦ Noise)

theorem commute (F : Y → (rowData) → ℝ) :
    (expectation Noise fun e ↦ 𝔼 A, F e A) = 𝔼 A, expectation Noise (fun e ↦ F e A) := by
  simp only [expectation,Finset.expect_sum_comm,← Finset.mul_expect]

theorem real_phase (D : offer) (s : Ks) (w : Y) :
    phase k D s w =
      score (testLaw s (0,w)) D - RowAverages.average (read k D) := by
  simp only [phase,response,deviation,part,profile,SquaredBias.expectation_sub,
    expectation_const,commute,read,PairBalance.eval,HelperEntropy.subset_eq,
    Prod.mk_add_mk,add_zero]
  refine congrArg (· - _) (Finset.expect_congr rfl fun A _ ↦ ?_)
  refine congrArg (expectation _) (funext fun e ↦ ?_)
  rw [add_comm w e,add_comm (e+w),add_assoc]
  rfl

theorem subtract (D : offer) (s : Ks) :
    score (SimultaneousKeys.actual k s) D - score (testLaw s 0) D =
      phase k D s (sig s) - phase k D s 0 := by
  rw [PairBalance.offset_score,real_phase,real_phase,sub_sub_sub_cancel_right]
  rfl

end

/-! ## A statistical advantage bound with no observer-size hypothesis -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Half" => (1/2:ℝ)^k
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)
local notation "offer" => ViewObserver k
local notation "pub" => publicSamples k
local notation "testLaw" => NativeHints.translated k

local notation "sig" => StoredParity.signal (native k) (publicSamples k)

local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "zeroView" => GSWOneCircular.zero (native k) N pub (fresh k)
local notation "adv" => advantage (native k) N pub (fresh k)

noncomputable def rank (D : offer) := meanRank (phase k D)

noncomputable def disclosed (D : offer) :=
  𝔼 s, |score (SimultaneousKeys.actual k s) D - score (testLaw s 0) D|

theorem strong (D : offer) : disclosed k D ^ 2 ≤ rank k D / 2^N := by
  simp only [disclosed,subtract]
  have ht := two (read k D) (fun _ ↦ Noise) (fun s ↦ sig s) (fun _ ↦ 0) (unit k D)
  rw [Fintype.card_fin] at ht
  exact ht

theorem advantage_le (D : offer) : adv D ≤ disclosed k D := by
  change |score realView D - score zeroView D| ≤ _
  rw [ZeroResponse.source_eq,ZeroResponse.zero_eq,← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

theorem finite (D : offer) : (adv D)^2 ≤ rank k D / 2^N :=
  (pow_le_pow_left₀ (abs_nonneg _) (advantage_le k D) 2).trans (strong k D)

theorem small (D : offer) (h : 2*k ≤ N) (hr : rank k D ≤ 2^(N-2*k)) :
    disclosed k D ≤ Half := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (strong k D).trans ?_
  rw [div_le_iff₀ (by positivity),div_pow,one_pow,div_pow,one_pow,one_div,← pow_mul,
    mul_comm k 2,inv_mul_eq_div]
  refine hr.trans ?_
  rw [le_div_iff₀ (by positivity),← pow_add,Nat.sub_add_cancel h]

end

section

local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

theorem per_key (D : ∀ i, ViewObserver i)
    (hr : ∀ᶠ i in atTop, rank i (D i) ≤ 2^(dimension i-2*i)) :
    negligible (fun i ↦ ENNReal.ofReal (disclosed i (D i))) := by
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [hr,OppositePlant.room] with i hi hh
  unfold OppositePlant.Room at hh
  exact ENNReal.ofReal_le_ofReal (small i _ (by omega) hi)

theorem original (D : ∀ i, ViewObserver i)
    (hr : ∀ᶠ i in atTop, rank i (D i) ≤ 2^(dimension i-2*i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) :=
  negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (advantage_le i (D i))) (per_key D hr)

end

end FormalProof4FHE.LWE.GSWOneCircular.RowShiftRank
