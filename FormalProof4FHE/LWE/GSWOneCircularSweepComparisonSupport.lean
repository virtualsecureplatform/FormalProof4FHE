import FormalProof4FHE.LWE.GSWOneCircularSweepComparisonRates

/-! # A uniform bound on the sum of magnitudes at each offset -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.SweepComparison
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeBias (iid_average uniform_average)
open NativeShort (price project mat)
open HelperEntropy (exchange)
open NativeExtend (medium)
open NativeSpread (fixed uniform start risk branch output simulate shifted embed SmallCost)
open NativeResize (widen merge discrepancy)
open TFHE.NoiseBounds
open HelperEntropy (padding modulus_split high)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot smaller square_bound poly_mono index_negligible)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open IntervalDepth (idx below keep budget budget_le split_modulus)
open IntervalCover (radiusAt)
open NativeLift (work cap cap_small mean_charge)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalCover (noise)
open Restriction (join masks Masks joined)
open IntervalLift (first second toll fee)
open LocalInterval (Partition block expand AffineOn Priced)
open ParityGrid (Place Layout encode model turn belongs)
open NativeParity (offset)
open IntervalDepth (observe)
open NativeHints (address address_pair address_body address_public)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open IntervalBits (high low band)
open LocalLevels (Active Internal Affected delta proxy change gap Paid Valid)
open IntervalBits (mass frame bitAt)
open DigitSlice (coefficient bill)
open WindowMask (SmallMean)

open ResponseBasis (Pair reference vector firstLevel)
open LocalLevels (phases)

open BlockMean (Uniform SmallMeans)

open BlockMean (Coins profile)
open PairPacking (Supported Packing)

open BlockSweep (Approximates Expansion sweep)
open PairPacking (Name)

open PairPacking (Meets)

open BlockMean (average)

/-! ## The estimate depends on the number of affected blocks -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k

local notation "Pos" => Fin (dimension k)

variable (a : ℕ)

variable {I : Type} (H : I → Finset (Fin (dimension k)))

local notation "mag" F:arg => (fun v ↦ |F v|)
variable {x y τ : ℝ} (h : Rates x y τ)

local notation "Rel" => Finset (Pos × Pos)

noncomputable def markHit (V : Rel) (i : I) : Bool :=
  decide (∃ p ∈ V, Meets (H i) p)

theorem restrict {F : Y → ℝ} {V : Rel} (hf : Supported k a V F) (x : ℝ) (L : List I) :
    sweep k a H x F L = sweep k a H x F (L.filter (markHit k H V)) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    by_cases hi : ∃ p ∈ V, Meets (H i) p
    · have he : markHit k H V i = true := by simp [markHit,hi]
      rw [List.filter_cons_of_pos he,sweep,sweep,ih]
    have he : ¬ markHit k H V i = true := by simp [markHit,hi]
    have hu := PairPacking.untouched k hf (H := H i) (fun p hp hh ↦ hi ⟨p,hp,hh⟩)
    rw [List.filter_cons_of_neg he,BlockSweep.skip k a H hu,ih]

theorem supports_abs {F : Y → ℝ} {V : Rel} (hf : Supported k a V F) :
    Supported k a V (mag F) := fun S hs v u ↦ congrArg abs (hf S hs v u)

variable [Fintype I]

theorem length {m : ℕ} (hp : Packing H m) (V : Rel) :
    (Finset.univ.toList.filter (markHit k H V)).length ≤ V.card := by
  rw [← List.toFinset_card_of_nodup (Finset.nodup_toList _ |>.filter _),List.toFinset_filter]
  simpa only [markHit,decide_eq_true_eq,Finset.toList_toFinset,PairPacking.hit] using
    PairPacking.hits hp V

include h

theorem local_bound {m r : ℕ} (hp : Packing H m)
    {F : Y → ℝ} {V : Rel} (hf : Supported k a V F) (hv : V.card ≤ r)
    (hr : (r:ℝ)*y ≤ 1/2) (v : Y) :
    |F v - sweep k a H x F Finset.univ.toList v| ≤
      2*τ*sweep k a H y (mag F) Finset.univ.toList v := by
  rw [restrict k a H hf,restrict k a H (supports_abs k a hf)]
  exact difference k a H h F _ ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((length k H hp V).trans hv)) (high h)).trans hr) v

end

/-! ## Pointwise bounds on a sum of absolute values are enough -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k

local notation "Pos" => Fin (dimension k)

variable (a : ℕ)

variable {I : Type} (H : I → Finset (Fin (dimension k)))

variable {x y τ : ℝ} (h : Rates x y τ)

local notation "Rel" => Finset (Pos × Pos)

def Budget (r : ℕ) (B : ℝ) (F : Y → ℝ) :=
  ∃ (J : Type) (_ : Fintype J) (V : J → Rel) (f : J → Y → ℝ),
    (∀ i, (V i).card ≤ r ∧ Supported k a (V i) (f i)) ∧
    (∀ v, (∑ i, |f i v|) ≤ B) ∧ F = ∑ i, f i

theorem bound {r : ℕ} {B : ℝ} {F : Y → ℝ} (hb : Budget k a r B F) (v : Y) :
    |F v| ≤ B := by
  obtain ⟨J,hJ,V,f,_,he,rfl⟩ := hb
  rw [Finset.sum_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (he v)

noncomputable def delta (x : ℝ) (L : List I) (F : Y → ℝ) :=
  F - sweep k a H x F L

theorem invariant {V : Rel} {F : Y → ℝ} (hf : Supported k a V F) (x : ℝ) (L : List I) :
    Supported k a V (sweep k a H x F L) := by
  induction L with
  | nil => exact hf
  | cons i L ih =>
    intro S hs v u
    simp only [sweep,ih S hs]
    have he : BlockMean.average k (H i) a (sweep k a H x F L) (v + BlockMean.lift k S a u) =
        BlockMean.average k (H i) a (sweep k a H x F L) v := by
      refine Finset.expect_congr rfl fun b _ ↦ ?_
      rw [add_right_comm,ih S hs]
    rw [he]

theorem supported {V : Rel} {F : Y → ℝ} (hf : Supported k a V F) (x : ℝ) (L : List I) :
    Supported k a V (delta k a H x L F) := by
  intro S hs v u
  rw [delta,Pi.sub_apply,Pi.sub_apply,hf S hs,invariant k a H hf x L S hs]

theorem sum_delta {J : Type} [Fintype J] (f : J → Y → ℝ) (x : ℝ) (L : List I) :
    delta k a H x L (∑ i, f i) = ∑ i, delta k a H x L (f i) := by
  simp only [delta,BlockSweep.sweep_sum,Finset.sum_sub_distrib]

end

/-! ## Iteration without a factor for the number of summands -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k

variable (a : ℕ)

variable {I : Type} (H : I → Finset (Fin (dimension k)))

variable {x y τ : ℝ} (h : Rates x y τ)

variable [Fintype I]
local notation "allI" => Finset.toList (Finset.univ : Finset I)

include h

theorem contract {m r : ℕ} (hp : Packing H m) (hr : (r:ℝ)*y ≤ 1/2)
    {B : ℝ} {F : Y → ℝ} (hf : Budget k a r B F) :
    Budget k a r (2*τ*B) (delta k a H x allI F) := by
  obtain ⟨J,hJ,V,f,hf,hb,rfl⟩ := hf
  refine ⟨J,hJ,V,fun i ↦ delta k a H x allI (f i),
    fun i ↦ ⟨(hf i).1,supported k a H (hf i).2 x allI⟩,?_,sum_delta k a H f x allI⟩
  intro v
  let g (i : J) (w : Y) := |f i w|
  have he (w : Y) : |(∑ i, g i) w| ≤ B := by
    rw [Finset.sum_apply,abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    exact hb w
  have hb' := BlockSweep.contract k a H (high h) h.hi _ he allI v
  have hh (i : J) (_ : i ∈ (Finset.univ : Finset J)) :
      |delta k a H x allI (f i) v| ≤ 2*τ*sweep k a H y (g i) allI v :=
    local_bound k a H h hp (hf i).2 (hf i).1 hr v
  refine (Finset.sum_le_sum hh).trans ?_
  rw [← Finset.mul_sum,← Finset.sum_apply,← BlockSweep.sweep_sum]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb') (mul_nonneg (by norm_num) h.pos)

theorem iterate {m r : ℕ} (hp : Packing H m) (hr : (r:ℝ)*y ≤ 1/2)
    {B : ℝ} {F : Y → ℝ} (hf : Budget k a r B F) (t : ℕ) :
    Budget k a r ((2*τ)^t*B) ((delta k a H x allI)^[t] F) := by
  induction t with
  | zero => simpa only [pow_zero,one_mul,Function.iterate_zero_apply] using hf
  | succ t ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact contract k a H h hp hr ih

end

end FormalProof4FHE.LWE.GSWOneCircular.SweepComparison
