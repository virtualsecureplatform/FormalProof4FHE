import FormalProof4FHE.LWE.GSWOneCircularCoupledVoteSecurity

/-! # A wider error allowance with negligible total cost -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WideCenter
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (rounds)
open Tangent.Clique.Direct.Flip.Original (size_eq)
open scoped Topology

/-! ## Room for an independently flooded challenge -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "a" => width k - width (FreeSet.index k) / 3
local notation "l" => 2^(width k - width (FreeSet.index k))
local notation "W" => width k
local notation "r" => width (FreeSet.index k) / 3 / 3
local notation "S" => 2^(width (FreeSet.index k)/3/3)
local notation "D" => (2^(width (FreeSet.index k)/3/3))^2
local notation "L" => PrecisionBudget.span k

def depth := r
def radius := S
def room := D

theorem power (z : ℕ) (hk : 1 ≤ k) (hr : 18*z ≤ rounds k) : (k+1)^z ≤ S := by
  have hl : 1 ≤ L := Nat.le_log_of_pow_le (by decide) (by omega)
  refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k+1)).le _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.le_div_iff_mul_le (by decide),Nat.le_div_iff_mul_le (by decide)]
  refine le_trans ?_ (FreeSet.below k)
  change (L+1)*z*3*3 ≤ L*rounds k
  nlinarith only [Nat.mul_le_mul_right z (show L+1 ≤ 2*L by omega),Nat.mul_le_mul_left L hr]

theorem plenty : ∀ᶠ i in atTop, narrowPrecision (FreeSet.index i) + 2 ≤ radius i := by
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop (18*5)),eventually_ge_atTop 2]
    with i hr hi
  have hx : narrowPrecision (FreeSet.index i) ≤ (i+1)^4 :=
    Nat.pow_le_pow_left (Nat.succ_le_succ (FreeSet.below_outer i)) _
  have hh : 1 ≤ (i+1)^4 := Nat.succ_le_of_lt (by positivity)
  exact (show narrowPrecision (FreeSet.index i) + 2 ≤ (i+1)^5 by
    rw [pow_succ]; nlinarith).trans (power i 5 (by omega) hr)

theorem enough (h : B+2 ≤ radius k) : B + radius k * B + radius k ≤ room k := by
  change B + S * B + S ≤ S^2
  change B+2 ≤ S at h
  nlinarith

theorem decay : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^(depth i))) := by
  rw [negligible_ofReal_iff (fun _ ↦ by positivity)]
  intro z
  have ht : Tendsto (fun i : ℕ ↦ (i:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun i ↦ by positivity) ?_ ht
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop (18*(z+1))),eventually_ge_atTop 1]
    with i hr hi
  have hh := (Nat.pow_le_pow_left (Nat.le_succ i) (z+1)).trans (power i (z+1) hi hr)
  change (i:ℝ)^z * (1/2:ℝ)^(depth i) ≤ (i:ℝ)⁻¹
  rw [depth,div_pow,one_pow,← mul_div_assoc,mul_one,← one_div,div_le_div_iff₀
    (by positivity) (by positivity),one_mul,← pow_succ]
  exact_mod_cast hh

theorem scales (j : Fin (native k).levels) :
    2^(j.val-a) * (l*D) ≤ 2^a := by
  have hw := (IntervalTriangle.widths k).2.2
  have hj : j.val < W := j.isLt
  rw [← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end

/-! ## Negligible cost at the wider error bound -/

section

variable (k : ℕ)
local notation "d" => aux k
local notation "N" => dimension k
local notation "n" => Nat.choose (aux k) 2
local notation "rad" => radiusAt k
local notation "retry" => retries k
local notation "a" => width k - width (FreeSet.index k) / 3
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "u" => 2^(width k-width (FreeSet.index k)/3)
local notation "W" => width k
local notation "M" => count k
local notation "r" => width (FreeSet.index k) / 3 / 3
local notation "D" => (2^(width (FreeSet.index k)/3/3))^2
local notation "fee" => Reduction.loss (count k) (radiusAt k) (retries k)
local notation "step" => NativeResize.movement (aux k) (Nat.choose (aux k) 2)
  (2^(width k-width (FreeSet.index k)/3)) ((2^(width (FreeSet.index k)/3/3))^2)

noncomputable def cost := NativeTriangle.realCost v u d M rad retry D a

theorem cap_bound : step ≤ NativeTriangle.cap.eval k * 2^(W-r) := by
  have hd : d ≤ N := IntervalTriangle.room k
  have ht : n ≤ N^2 := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hd _)
  have hh := (IntervalTriangle.widths k).2.2
  have hu : u ≤ 2^(W-r) := Nat.pow_le_pow_right (by decide) (by omega)
  have hm : D*u ≤ 2^(W-r) := by
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : 1 ≤ (k+1)^4 := Nat.succ_le_of_lt (by positivity)
  simp only [NativeTriangle.cap,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_mul,
    Polynomial.eval_X,Polynomial.eval_one,size_eq]
  rw [show step = u + n*(D*u) + d*u by unfold NativeResize.movement; ring,
    add_mul,add_mul,one_mul]
  refine Nat.add_le_add (Nat.add_le_add hu ?_) (Nat.mul_le_mul hd hu)
  exact Nat.mul_le_mul (ht.trans (Nat.le_mul_of_pos_right _ he)) hm

theorem flood : fee step ≤ ((NativeTriangle.cap.eval k : ℕ) : ℝ) * IntervalBits.loss k r := by
  have hv : 1 ≤ NativeTriangle.cap.eval k := by
    simp only [NativeTriangle.cap,Polynomial.eval_add,Polynomial.eval_one]
    omega
  have hc : (1:ℝ) ≤ NativeTriangle.cap.eval k := by exact_mod_cast hv
  have hm : (step:ℝ) ≤ ((NativeTriangle.cap.eval k : ℕ) : ℝ) * ((2^(W-r):ℕ):ℝ) := by
    exact_mod_cast cap_bound k
  unfold IntervalBits.loss Reduction.loss
  rw [mul_left_comm ((NativeTriangle.cap.eval k : ℕ) : ℝ),mul_add ((NativeTriangle.cap.eval k : ℕ) : ℝ),
    ← mul_div_assoc ((NativeTriangle.cap.eval k : ℕ) : ℝ)]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right hm (by positivity)
  exact le_mul_of_one_le_left (by positivity) hc

theorem rounding : negligible (fun i ↦ ENNReal.ofReal (IntervalBits.loss i (depth i))) := by
  refine negligible_of_eventuallyLE ?_
    (scaled rowPolynomial (scaled (IntervalBits.factor + 2) decay))
  filter_upwards [IntervalCover.eventually_ready] with i hi
  rw [rowPolynomial_eval]
  have ht := IntervalTriangle.widths i
  exact ENNReal.ofReal_le_ofReal (IntervalBits.loss_bound i hi (by unfold depth; omega))

theorem small : negligible (fun i ↦ ENNReal.ofReal (cost i)) := by
  have hr := scaled rowPolynomial IntervalTriangle.decay
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add (scaled NativeTriangle.cap rounding) hr) IntervalTriangle.rounding)
  filter_upwards [FreeSet.ready] with i hi
  rw [rowPolynomial_eval]
  exact ENNReal.ofReal_le_ofReal
    (add_le_add (add_le_add (flood i) (IntervalTriangle.rates i hi.2.1).2) le_rfl)

end

end FormalProof4FHE.LWE.GSWOneCircular.WideCenter
