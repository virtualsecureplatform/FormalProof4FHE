import FormalProof4FHE.LWE.GSWOneCircularIntervalCeilingSecurity
import FormalProof4FHE.LWE.GSWOneCircularNativeTriangleCircuit

/-! # A short triangular source and its reuse budget -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalTriangle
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
open StoredParity.Circuit.Correction.Worst.Padding
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size_eq)
open FreeSet (aux rounds)
open PrecisionBudget (span)
open NativeTriangle (cap)

/-! ## A small triangular table for the interval sampler -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "W" => width k
local notation "q" => modulus k
local notation "w" => width (FreeSet.index k)
local notation "d" => aux k
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "L" => span k
local notation "p" => modulus (FreeSet.index k)
local notation "r" => width (FreeSet.index k) / 3
local notation "a" => width k - width (FreeSet.index k) / 3
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "l" => 2^(width k - width (FreeSet.index k))
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "u" => 2^(width k-width (FreeSet.index k)/3)
local notation "h" => 2^(width (FreeSet.index k)-width (FreeSet.index k)/3)

theorem widths : r ≤ b ∧ b ≤ w ∧ w ≤ W := by
  have ht : w ≤ W := Nat.pow_le_pow_left (Nat.succ_le_succ (FreeSet.below_outer k)) 2
  omega

theorem room : d ≤ N := by
  have hr : rounds k ≤ K := (Nat.log_le_self _ _).trans (Nat.log_le_self _ _)
  have hw : w ≤ K^2 := (widths k).2.2
  rw [FreeSet.aux,dim_formula]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) hw).trans
    (by
      rw [mul_assoc,← pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))

def split : Fin d ⊕ Fin (N-d) ≃ Fin N :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (room k)))

theorem small_split : p = v*h := by
  rw [show p = 2^w by unfold modulus; rfl,← pow_add,Nat.add_sub_of_le (Nat.div_le_self _ _)]

theorem large_split : q = u*v := by
  have ⟨hx,hy,hz⟩ := widths k
  rw [show q = 2^W by unfold modulus; rfl,← pow_add,Nat.sub_add_cancel (by omega)]

theorem lift : q = l*p := OuterLWE.split k (FreeSet.below_outer k)

theorem factor : 2^a = l*2^b := by
  have ht := (widths k).2.2
  rw [← pow_add,show W-w+b = a by omega]

theorem scales (he : B ≤ v) (j : Fin (native k).levels) :
    2^(j.val-a) * (l*B) ≤ 2^a := by
  have hw := (widths k).2.2
  have hj : j.val < W := j.isLt
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)).trans ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem power (z : ℕ) (hk : 1 ≤ k) (hr : 6*z ≤ rounds k) : K^z ≤ v := by
  have hl : 1 ≤ L := Nat.le_log_of_pow_le (by decide) (by omega)
  refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) K).le _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.le_div_iff_mul_le (by decide)]
  refine le_trans ?_ (FreeSet.below k)
  change (L+1)*z*3 ≤ L*rounds k
  nlinarith only [Nat.mul_le_mul_right z (show L+1 ≤ 2*L by omega),Nat.mul_le_mul_left L hr]

theorem enough : ∀ᶠ i in atTop, narrowPrecision (FreeSet.index i) ≤ 2^(width (FreeSet.index i)/3) := by
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop (6*4)),eventually_ge_atTop 1]
    with i hi hh
  exact (Nat.pow_le_pow_left (Nat.succ_le_succ (FreeSet.below_outer i)) 4).trans (power i 4 hh hi)

open scoped Topology

theorem decay : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^(width (FreeSet.index i)/3))) := by
  rw [negligible_ofReal_iff (fun _ ↦ by positivity)]
  intro z
  have ht : Tendsto (fun i : ℕ ↦ (i:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun i ↦ by positivity) ?_ ht
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop (6*(z+1))),eventually_ge_atTop 1]
    with i hr hk
  have hh := (Nat.pow_le_pow_left (Nat.le_succ i) (z+1)).trans (power i (z+1) hk hr)
  change (i:ℝ)^z * (1/2:ℝ)^(width (FreeSet.index i)/3) ≤ (i:ℝ)⁻¹
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,← one_div,div_le_div_iff₀
    (by positivity) (by positivity),one_mul,← pow_succ]
  exact_mod_cast hh

end

/-! ## Statistical and rounding costs on the shortened table -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "w" => width (FreeSet.index k)
local notation "d" => aux k
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "T" => Nat.choose (aux k) 2
local notation "r" => width (FreeSet.index k) / 3
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "u" => 2^(width k-width (FreeSet.index k)/3)
local notation "fee" => Reduction.loss (count k) (radiusAt k) (retries k)
local notation "C_T" => Recycle.cost (Nat.choose (aux k) 2) (count k)
local notation "sizeVec" => Fintype.card (Recycle.Vec (2^(width (FreeSet.index k)/3)) (aux k))
local notation "sizeCol" => Fintype.card (Recycle.Col (2^(width (FreeSet.index k)/3)) (aux k))
local notation "step" => NativeResize.movement (aux k) (Nat.choose (aux k) 2)
  (2^(width k-width (FreeSet.index k)/3)) (narrowPrecision (FreeSet.index k))
local notation "rate" => (count k : ℝ) * (1/2:ℝ)^(width (FreeSet.index k)/3)

theorem margin (hr : 1 ≤ rounds k) : v^(d+1) * 2^(2*r) ≤ 2^T := by
  rw [← pow_mul,← pow_add,Nat.choose_two_right]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.le_div_iff_mul_le (by decide)]
  have hd : 2*w ≤ d := Nat.mul_le_mul_right _ (by omega : 2 ≤ 2*rounds k)
  by_cases he : r = 0
  · simp only [he,zero_mul,mul_zero,add_zero,Nat.zero_le]
  have hx : 6*r ≤ d := by omega
  have hy : 6 ≤ d := by omega
  nlinarith only [Nat.mul_le_mul_right (d+3) hx,Nat.mul_le_mul_left d
    (show d+3 ≤ 3*(d-1) by omega)]

theorem cost_bound (j z m x : ℕ)
    (hh : x * 2^(2*j) ≤ 2^z) :
    Recycle.cost z m x ≤ m * (1 / 2 : ℝ)^j := by
  have hmargin : (x : ℝ) * 2^(2*j) ≤ (2 : ℝ)^z := by exact_mod_cast hh
  unfold Recycle.cost
  refine mul_le_mul_of_nonneg_left ((div_le_self (Real.sqrt_nonneg _) (by norm_num)).trans ?_)
    (Nat.cast_nonneg _)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 1 / (2 : ℝ) ^ (2 * j) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      simpa only [one_mul] using hmargin
    _ = _ := by rw [div_pow, one_pow, div_pow, one_pow, ← pow_mul, Nat.mul_comm j 2]

theorem rates (hr : 1 ≤ rounds k) : C_T sizeCol ≤ rate ∧ C_T sizeVec ≤ rate := by
  have hh (x : ℕ) (hx : x ≤ v^(d+1)) : C_T x ≤ rate :=
    cost_bound r T M x ((Nat.mul_le_mul_right _ hx).trans (margin k hr))
  constructor
  · apply hh
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_succ]
  apply hh
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  exact Nat.pow_le_pow_right (by positivity) (Nat.le_succ _)

theorem cap_bound : step ≤ cap.eval k * u := by
  have hd : d ≤ N := room k
  have ht : T ≤ N^2 := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hd _)
  have he : B ≤ (k+1)^4 := Nat.pow_le_pow_left (Nat.succ_le_succ (FreeSet.below_outer k)) _
  rw [show step = (1+T*B+d)*u by unfold NativeResize.movement; ring]
  simp only [NativeTriangle.cap,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_mul,
    Polynomial.eval_X,Polynomial.eval_one,size_eq]
  gcongr

theorem flood : fee step ≤ ((NativeTriangle.cap.eval k : ℕ) : ℝ) * IntervalBits.loss k r := by
  have hv : 1 ≤ cap.eval k := by
    simp only [NativeTriangle.cap,Polynomial.eval_add,Polynomial.eval_one]
    omega
  have hc : (1:ℝ) ≤ cap.eval k := by exact_mod_cast hv
  have hm : (step:ℝ) ≤ ((NativeTriangle.cap.eval k : ℕ) : ℝ) * ((u:ℕ):ℝ) := by
    exact_mod_cast cap_bound k
  unfold IntervalBits.loss Reduction.loss
  rw [mul_left_comm ((NativeTriangle.cap.eval k : ℕ) : ℝ),mul_add ((NativeTriangle.cap.eval k : ℕ) : ℝ),
    ← mul_div_assoc ((NativeTriangle.cap.eval k : ℕ) : ℝ)]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right hm (by positivity)
  exact le_mul_of_one_le_left (by positivity) hc

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalTriangle
