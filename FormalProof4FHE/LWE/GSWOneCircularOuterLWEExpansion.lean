import FormalProof4FHE.LWE.GSWOneCircularOuterLWEConditional

/-! # Polynomially bounded shifts for the interval sampler -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OuterLWE
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
open NativeSpread (SmallCost)
open FreeSet (aux)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open NativeLift (work)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open NativeResize (widen)
open NativeShort (project)
open IntervalCover (noise radiusAt)
open FormalProof4FHE.BlockBinary
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open BinaryAux (code Image projected)

def padding (k j : ℕ) := 2^(width k - width j)
instance padding_ne (k j : ℕ) : NeZero (padding k j) := ⟨by unfold padding; positivity⟩

noncomputable def factor : Polynomial ℕ :=
  ((Tangent.Clique.Direct.Flip.Original.size+1)*(Polynomial.X+1)^4)*(2*IntervalCover.poly)
section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "W" => width k
local notation "V" j:arg => modulus j
local notation "Q" => modulus k
local notation "U" j:arg => padding k j
local notation "R" => radiusAt k

local notation "J" => FreeSet.index k
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "L" h:arg => Reduction.loss (count k) (radiusAt k) (retries k) h

theorem split {j : ℕ} (hj : j ≤ k) : Q = U j * V j := by
  have h : width j ≤ W := Nat.pow_le_pow_left (Nat.succ_le_succ hj) _
  rw [padding,show Q = 2^W by unfold modulus; rfl,show V j = 2^width j by unfold modulus; rfl,
    ← pow_add,Nat.sub_add_cancel h]

theorem shift_bound (hk : IntervalCover.Ready k) {j : ℕ} (hj : j ≤ k)
    {x : ℕ} (hx : x ≤ U j *((N+1)*(k+1)^4)) : x * 2^width j ≤ factor.eval k * R := by
  have hu : U j * 2^width j ≤ 2*IntervalCover.poly.eval k * R := by
    rw [show 2^width j = V j by unfold modulus; rfl,← split k hj,← IntervalCover.radius_factor hk]
    exact Nat.mul_le_mul_right _ (IntervalCover.factor_bounds k).2
  simp only [factor,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
    Polynomial.eval_pow,Polynomial.eval_ofNat,size_eq]
  rw [mul_assoc]
  refine le_trans (Nat.mul_le_mul_right _ hx) ?_
  rw [mul_comm (U j),mul_assoc]
  exact Nat.mul_le_mul_left _ hu

theorem loss_bound (hk : IntervalCover.Ready k) {j : ℕ} (hj : j ≤ k)
    {x : ℕ} (hx : x ≤ U j *((N+1)*(k+1)^4)) :
    L x ≤ (M:ℝ) * (((factor+2).eval k : ℕ) * (1/2:ℝ)^width j) := by
  unfold Reduction.loss
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Polynomial.eval_add,Polynomial.eval_ofNat,Nat.cast_add,Nat.cast_ofNat,add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num)
    (by norm_num) (Nat.pow_le_pow_left (Nat.succ_le_succ hj) 2)) (by norm_num))
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  have h : x * 2^width j ≤ factor.eval k * (2 * R + 1) :=
    (shift_bound k hk hj hx).trans (Nat.mul_le_mul_left _ (by omega))
  exact_mod_cast h

noncomputable def residual (δ : ℝ) :=
  L (U J + N*U J) + ((N:ℝ)*δ + L (U J * (B+N*B)))

theorem small {x : ℕ → ℕ}
    (hx : ∀ k, x k ≤ padding k (FreeSet.index k) *((dimension k+1)*(k+1)^4)) :
    negligible (fun i ↦ ENNReal.ofReal (Reduction.loss (count i) (radiusAt i) (retries i) (x i))) := by
  refine negligible_of_eventuallyLE ?_ (scaled rowPolynomial (scaled (factor + 2) FreeSet.decay))
  filter_upwards [IntervalCover.eventually_ready] with i hi
  rw [rowPolynomial_eval]
  exact ENNReal.ofReal_le_ofReal (loss_bound i hi (FreeSet.below_outer i) (hx i))

theorem residual_small {δ : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (δ i))) :
    negligible (fun i ↦ ENNReal.ofReal (residual i (δ i))) := by
  have hn : negligible (fun i ↦ ENNReal.ofReal ((dimension i:ℝ)*δ i)) := by
    simpa only [size_eq] using scaled Tangent.Clique.Direct.Flip.Original.size he
  refine negligible_ofReal_add (small ?_) (negligible_ofReal_add hn (small ?_))
  · intro i
    have hh := Nat.mul_le_mul_left (padding i (FreeSet.index i))
      (Nat.le_mul_of_pos_right (dimension i + 1) (show 0 < (i+1)^4 by positivity))
    rw [mul_add,mul_one,mul_comm _ (dimension i),add_comm _ (padding i _)] at hh
    exact hh
  intro i
  apply Nat.mul_le_mul_left
  rw [add_comm,← add_one_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (FreeSet.below_outer i)) _)

end

end FormalProof4FHE.LWE.GSWOneCircular.OuterLWE
