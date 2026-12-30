import FormalProof4FHE.LWE.GSWOneCircularShortIndexChoice

/-! # The noise margin at the smaller index -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ShortIndex
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open RecycleVariance (error)
open FreeSet (aux rounds)

open Tangent.Clique.Direct.Flip.Original (size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open HighWord (hi)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage

open PrecisionBudget (span)

/-! ## Precision remaining after the change of modulus -/

section
variable (k : ℕ)
local notation "L" => span k
local notation "R" => rounds k
local notation "w" => width (FreeSet.index k)
local notation "w₀" => width (FreeSet.index (start k))
local notation "K" => k+1

def spare := w / 1000

theorem power (b : ℕ) (hk : 1 ≤ k) (hr : 2000*(b+1) ≤ R) :
    k^b * k ≤ 2^(spare k) := by
  have hl : 1 ≤ L := Nat.le_log_of_pow_le (by decide) (by omega)
  have h₂ : k ≤ 2^(L+1) := (Nat.le_succ k).trans
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) K).le
  rw [← pow_succ]
  refine (Nat.pow_le_pow_left h₂ _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [spare,Nat.le_div_iff_mul_le (by decide)]
  refine le_trans ?_ (FreeSet.below k)
  nlinarith only [Nat.mul_le_mul_right (b+1) (show L+1 ≤ 2*L by omega),
    Nat.mul_le_mul_left L hr]

open scoped Topology

theorem decay : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^spare i)) := by
  rw [negligible_ofReal_iff (fun _ ↦ by positivity)]
  intro b
  have ht : Tendsto (fun i : ℕ ↦ (i:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun i ↦ by positivity) ?_ ht
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop (2000*(b+1))),
    eventually_ge_atTop 1] with i hr hi
  change (i:ℝ)^b * (1/2:ℝ)^spare i ≤ (i:ℝ)⁻¹
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,← one_div,div_le_div_iff₀
    (by positivity) (by positivity),one_mul]
  exact_mod_cast power i b hi hr

theorem slack (hr : 5000 ≤ R) :
    w - w₀ + spare k ≤ WideCenter.depth k := by
  have hh := (widths k hr).1
  change w - w₀ + w / 1000 ≤ w / 3 / 3
  omega

end

/-! ## A negligible bound on the lifted comparison error -/

section
variable (k : ℕ)
local notation "R" => rounds k
local notation "d" => aux k
local notation "K" => k+1
local notation "S" => WideCenter.radius k
local notation "t" => 2^(width (FreeSet.index k) - width (FreeSet.index (start k)))
local notation "A" => WiderRow.radius k (start k)
local notation "B₀" => narrowPrecision (FreeSet.index (start k))
local notation "factor" => (1/2:ℝ)^(spare k)

noncomputable def premium : Polynomial ℕ :=
  let N := Tangent.Clique.Direct.Flip.Original.size
  N * N * (2*N + (Polynomial.X+1)^4 + 2 + 2)

theorem rate (hr : 5000 ≤ R) :
    (A:ℝ) / (2*S+1) ≤ ((2*d+K^4+2:ℕ):ℝ) * factor := by
  have hh : B₀ ≤ K^4 :=
    Nat.pow_le_pow_left (Nat.succ_le_succ ((FreeSet.below_outer _).trans (le k))) _
  have hn : 1 ≤ t := Nat.succ_le_of_lt (by positivity)
  have he : A ≤ (2*d+K^4+2)*t := by
    unfold WiderRow.radius
    nlinarith only [Nat.mul_le_mul_left t hh,Nat.mul_le_mul_left d hn,hn]
  have hc : t * 2^(spare k) ≤ S := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (slack k hr)
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  have he' : (A:ℝ) ≤ ((2*d+K^4+2:ℕ):ℝ) * t := by exact_mod_cast he
  have hc' : (t:ℝ)*2^(spare k) ≤ 2*(S:ℝ)+1 := by
    refine le_trans (b := (S:ℝ)) (by exact_mod_cast hc) ?_
    linarith [Nat.cast_nonneg (α := ℝ) S]
  exact (mul_le_mul_of_nonneg_right he' (by positivity)).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hc' (by positivity)))

theorem loss (hr : 5000 ≤ R) :
    WiderRow.error k (start k) ≤ ((premium.eval k:ℕ):ℝ)*factor := by
  have he : (1/2:ℝ)^(WideCenter.depth k) ≤ factor :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) ((Nat.le_add_left _ _).trans (slack k hr))
  have hd := IntervalTriangle.room k
  have hb : d*d*(2*d+K^4+2+2) ≤ premium.eval k := by
    simp only [premium,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_ofNat,Polynomial.eval_one,Polynomial.eval_X,size_eq]
    gcongr
  rw [WiderRow.error,Reduction.loss]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (rate k hr) (mul_le_mul_of_nonneg_left he (by norm_num)))
    (Nat.cast_nonneg _)).trans ?_
  rw [← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by positivity)

theorem small : negligible (fun i ↦ ENNReal.ofReal (WiderRow.error i (start i))) := by
  refine negligible_of_eventuallyLE ?_ (scaled premium decay)
  filter_upwards [large] with i hi
  exact ENNReal.ofReal_le_ofReal (loss i hi)

end

end FormalProof4FHE.LWE.GSWOneCircular.ShortIndex
