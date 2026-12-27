import FormalProof4FHE.LWE.GSWOneCircularCommonResponseEstimate

/-! # A single rank bound for the original fresh experiment -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CommonResponse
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

open RowShiftRank (phase)
open PairBalance (test)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Half" => (1/2:ℝ)^k
local notation "offer" => ViewObserver k
local notation "pub" => publicSamples k

local notation "Y" => Affine.Body k

local notation "adv" => advantage (native k) N pub (fresh k)

noncomputable def rank (D : offer) := ((translates (gap k D)).rank : ℝ)

theorem point (D : offer) (w : Y) : gap k D w ^ 2 ≤ rank k D / 2^N := by
  refine (RowShiftRank.point (gap k D) w).trans ?_
  rw [rank,← mul_one_div]
  exact mul_le_mul_of_nonneg_left (energy k D) (Nat.cast_nonneg _)

theorem finite (D : offer) : adv D ^ 2 ≤ rank k D / 2^N := by
  rw [origin,sq_abs]
  exact point k D 0

theorem small (D : offer) (h : 2*k ≤ N) (hr : rank k D ≤ 2^(N-2*k)) :
    adv D ≤ Half := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (finite k D).trans ?_
  rw [div_le_iff₀ (by positivity),div_pow,one_pow,div_pow,one_pow,one_div,← pow_mul,
    mul_comm k 2,inv_mul_eq_div]
  refine hr.trans ?_
  rw [le_div_iff₀ (by positivity),← pow_add,Nat.sub_add_cancel h]

end

section

local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

theorem original (D : ∀ i, ViewObserver i)
    (hr : ∀ᶠ i in atTop, rank i (D i) ≤ 2^(dimension i-2*i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [hr,OppositePlant.room] with i hi hh
  unfold OppositePlant.Room at hh
  exact ENNReal.ofReal_le_ofReal (small i _ (by omega) hi)

end

end FormalProof4FHE.LWE.GSWOneCircular.CommonResponse
