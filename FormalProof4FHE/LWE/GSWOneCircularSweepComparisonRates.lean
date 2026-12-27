import FormalProof4FHE.LWE.GSWOneCircularPairFunctionsSecurity

/-! # Contraction by comparing two rates of block randomization -/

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

/-! ## Comparing two rates of independent block randomization -/

section

/-- For the larger rate y, λ bounds the ratio x/y without a division. -/
structure Rates (x y τ : ℝ) : Prop where
  lo : 0 ≤ x
  order : x ≤ y
  hi : y ≤ 1
  pos : 0 ≤ τ
  ratio : x ≤ τ*y

variable {x y τ : ℝ} (h : Rates x y τ)
include h

theorem high : 0 ≤ y := h.lo.trans h.order
theorem low : x ≤ 1 := h.order.trans h.hi

theorem excess {p b d α β : ℝ} (hp : 0 ≤ p) (hb : p * |b| ≤ τ*α)
    (hd : p * |d| ≤ β) :
    (p*(1-y)) * |(1-x)*b + x*d| ≤ τ*((1-y)*α + y*β) := by
  have hn := sub_nonneg.mpr h.hi
  have hh := sub_nonneg.mpr (low h)
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (mul_nonneg hp hn)).trans ?_
  rw [mul_add,mul_add τ,abs_mul,abs_mul,abs_of_nonneg hh,abs_of_nonneg h.lo]
  apply add_le_add
  · rw [show p*(1-y)*((1-x)*|b|) = (1-y)*((1-x)*(p*|b|)) by ring,mul_left_comm τ]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (by positivity)
      (sub_le_self _ h.lo)).trans hb) hn
  rw [show p*(1-y)*(x*|d|) = ((1-y)*x)*(p*|d|) by ring,← mul_assoc τ]
  exact (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left h.lo (sub_le_self _ (high h))).trans h.ratio) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hd (mul_nonneg h.pos (high h)))

theorem step {p b d α β : ℝ} (hp : 0 ≤ p) (hb : p * |b| ≤ α)
    (hd : p * |d| ≤ β) :
    (p*(1-y)) * |(1-x)*b + x*d| ≤ (1-y)*α + y*β := by
  have h₁ : Rates x y 1 := ⟨h.lo,h.order,h.hi,zero_le_one,by simpa using h.order⟩
  simpa only [one_mul] using excess h₁ hp (α := α) (by simpa using hb) hd

end

/-! ## Domination of the signed change by a positive average -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k
local notation "SetK" => Finset (Fin (dimension k))

variable (a : ℕ)

variable {I : Type} (H : I → Finset (Fin (dimension k)))

local notation "mag" F:arg => (fun v ↦ |F v|)
variable {x y τ : ℝ} (h : Rates x y τ)

theorem avg {p : ℝ} (hp : 0 ≤ p) (S : SetK) {F G : Y → ℝ}
    (hb : ∀ v, p * |F v| ≤ G v) (v : Y) :
    p * |average k S a F v| ≤ average k S a G v := by
  unfold BlockMean.average
  refine (mul_le_mul_of_nonneg_left (Finset.abs_expect_le _ _) hp).trans ?_
  rw [Finset.mul_expect]
  exact Finset.expect_le_expect fun _ _ ↦ hb _

include h

theorem compare (F : Y → ℝ) (L : List I) (v : Y) :
    (1-y)^L.length * |sweep k a H x F L v| ≤ sweep k a H y (mag F) L v := by
  induction L generalizing v with
  | nil => simp [sweep]
  | cons i L ih =>
    rw [sweep,sweep,List.length_cons,pow_succ]
    have hp := pow_nonneg (sub_nonneg.mpr h.hi) L.length
    exact step h hp (ih v) (avg k a hp (H i) ih v)

theorem rest (F : Y → ℝ) (L : List I) (v : Y) :
    (1-y)^L.length * |sweep k a H x F L v - (1-x)^L.length * F v| ≤
      τ * (sweep k a H y (mag F) L v - (1-y)^L.length * |F v|) := by
  induction L generalizing v with
  | nil => simp [sweep]
  | cons i L ih =>
    have hp := pow_nonneg (sub_nonneg.mpr h.hi) L.length
    have ht := excess h hp (ih v) (avg k a hp (H i) (compare k a H h F L) v)
    rw [sweep,sweep,List.length_cons,pow_succ,pow_succ]
    convert ht using 1 <;> ring_nf

theorem floor (F : Y → ℝ) (L : List I) (v : Y) :
    (1-y)^L.length * |F v| ≤ sweep k a H y (mag F) L v := by
  have h₀ : Rates 0 y 0 := ⟨le_rfl,high h,h.hi,le_rfl,by simp⟩
  simpa only [BlockSweep.zero] using compare k a H h₀ F L v

end

/-! ## Contraction on short lists of blocks -/

section

theorem bernoulli {x : ℝ} (hu : x ≤ 1) (n : ℕ) :
    1 - n*x ≤ (1-x)^n := by
  simpa only [mul_neg,sub_eq_add_neg] using
    one_add_mul_le_pow (show -2 ≤ -x by linarith) n

theorem shrink {c z d p q τ : ℝ} (hp : 1/2 ≤ p) (hc : 1-τ ≤ c) (hc' : c ≤ 1)
    (he : p * |d - c*z| ≤ τ*(q - p*|z|)) :
    |z-d| ≤ 2*τ*q := by
  have h : p * |z - c*z| ≤ τ * (p * |z|) := by
    rw [← one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hc'),mul_left_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) (abs_nonneg _))
  have ht := mul_le_mul_of_nonneg_left (abs_sub_le z (c*z) d) (show 0 ≤ p by linarith)
  rw [abs_sub_comm (c*z) d,mul_add] at ht
  have hf := mul_le_mul_of_nonneg_right hp (abs_nonneg (z-d))
  linarith

end

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k

variable (a : ℕ)

variable {I : Type} (H : I → Finset (Fin (dimension k)))

local notation "mag" F:arg => (fun v ↦ |F v|)
variable {x y τ : ℝ} (h : Rates x y τ)

include h

theorem difference (F : Y → ℝ) (L : List I) (hl : (L.length:ℝ)*y ≤ 1/2) (v : Y) :
    |F v - sweep k a H x F L v| ≤ 2*τ*sweep k a H y (mag F) L v := by
  refine shrink ?_ ?_ ?_ (rest k a H h F L v)
  · exact le_trans (by linarith) (bernoulli h.hi L.length)
  · refine le_trans ?_ (bernoulli (low h) L.length)
    have ht := mul_le_mul_of_nonneg_left h.ratio (Nat.cast_nonneg (α := ℝ) L.length)
    rw [mul_left_comm] at ht
    exact sub_le_sub_left (ht.trans (mul_le_of_le_one_right h.pos (by linarith))) _
  exact pow_le_one₀ (sub_nonneg.mpr (low h)) (sub_le_self _ h.lo)

end

end FormalProof4FHE.LWE.GSWOneCircular.SweepComparison
