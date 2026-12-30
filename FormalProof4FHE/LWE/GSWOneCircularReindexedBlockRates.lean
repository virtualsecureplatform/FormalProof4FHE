import FormalProof4FHE.LWE.GSWOneCircularShortIndexSecurity

/-! # Changing the sample count in the stored comparison -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ReindexedBlock
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open HighWord (hi)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage

open FreeSet (index)

open NativeResize (movement)
open OuterLWE (padding)

/-! ## Recycling a batch supplied at a smaller parameter -/

section
variable (k j : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "M" => count k
local notation "T" => count j
local notation "d" => aux j
local notation "V" => modulus (FreeSet.index j)
local notation "U" => padding k (FreeSet.index j)
local notation "B" => narrowPrecision (FreeSet.index j)
local notation "charge" x:arg => Reduction.loss (count k) (radiusAt k) (retries k) x
local notation "rate" => ((count k:ℝ)*(1/2:ℝ)^j)
theorem hash {x : ℕ} (hx : x ≤ V^(d+1)) :
    Recycle.cost T M x ≤ rate := by
  refine IntervalTriangle.cost_bound j T M x ?_
  have hd := IntervalTriangle.room j
  have hv : V ≤ modulus j := by
    unfold modulus
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (Nat.succ_le_succ (FreeSet.below_outer j)) 2)
  have hc : publicSamples j ≤ T := by unfold count errorCount; omega
  have hb : x ≤ (modulus j)^(dimension j+1) := hx.trans ((Nat.pow_le_pow_left hv _).trans
    (Nat.pow_le_pow_right (NeZero.pos _) (Nat.succ_le_succ hd)))
  exact (Nat.mul_le_mul_right _ hb).trans ((masking_cardinality_margin j).trans
    (Nat.pow_le_pow_right (by decide) hc))

def volume := U * ((N+1)*K^4)

theorem distance (hj : j ≤ k) :
    movement d M U B ≤ (M+2) * volume k j := by
  have ha : B ≤ K^4 := Nat.pow_le_pow_left (Nat.succ_le_succ ((FreeSet.below_outer j).trans hj)) _
  have hd : d ≤ N := (IntervalTriangle.room j).trans (by rw [dim_formula,dim_formula]; gcongr)
  have hu : U + d*U ≤ volume k j := by
    have he := Nat.mul_le_mul_left U (Nat.le_mul_of_pos_right (N+1)
      (show 0 < K^4 by positivity))
    unfold volume
    rw [mul_add,mul_one,mul_comm U N,add_comm _ U] at he
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) U).trans he
  have hh : U*B ≤ volume k j := Nat.mul_le_mul_left _ (ha.trans (Nat.le_mul_of_pos_left _
    (Nat.succ_pos _)))
  unfold movement
  rw [mul_left_comm U M,add_right_comm,add_comm _ (M*_)]
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hh) (hu.trans (Nat.le_mul_of_pos_left _ (by decide)))

theorem count_le (hj : j ≤ k) : T ≤ M := by
  unfold count
  rw [← rowPolynomial_eval,← rowPolynomial_eval]
  exact Mini.Remix.poly_mono _ hj

theorem fee (hj : j ≤ k) :
    charge (movement d T U B) ≤ ((M+2:ℕ):ℝ) * charge (volume k j) := by
  have hh : (movement d T U B:ℝ) ≤ ((M+2:ℕ):ℝ) * volume k j := by
    have hh : movement d T U B ≤ movement d M U B := by
      have hm := count_le k j hj
      unfold movement
      gcongr
    exact_mod_cast hh.trans (distance k j hj)
  unfold Reduction.loss
  rw [mul_left_comm ((M+2:ℕ):ℝ) (M:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add,← mul_div_assoc]
  refine add_le_add (div_le_div_of_nonneg_right hh (by positivity)) ?_
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ M+2 by omega))

noncomputable def loss :=
  ((M+2:ℕ):ℝ) * charge (volume k j) + rate + rate

theorem preservation (hj : j ≤ k) :
    charge (movement d T U B) + rate + rate ≤ loss k j :=
  add_le_add (add_le_add (fee k j hj) le_rfl) le_rfl

end

/-! ## Negligibility for any polynomially related index -/

section
variable {a : ℕ} {f : ℕ → ℕ}

def Scale (a : ℕ) (f : ℕ → ℕ) :=
  ∀ᶠ i in atTop, f i ≤ i ∧ i ≤ (f i)^a

theorem grows (h : Scale a f) : Tendsto f atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [h,eventually_gt_atTop (b^a)] with i hi hx
  by_contra! hb
  exact hx.not_ge (hi.2.trans (Nat.pow_le_pow_left hb.le a))

theorem preserve (h : Scale a f) {g : ℕ → ℝ≥0∞} (hg : negligible g) :
    negligible (fun i ↦ g (f i)) := by
  intro n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((hg (a*n)).comp (grows h)) (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [h] with i hi
  simp only [Function.comp_apply,pow_mul]
  have he : (i : ℝ≥0∞) ≤ (f i : ℝ≥0∞)^a := by exact_mod_cast hi.2
  gcongr

theorem motion (h : Scale a f) :
    negligible (fun i ↦ ENNReal.ofReal (Reduction.loss (count i) (radiusAt i) (retries i)
      (volume i (f i)))) := by
  refine negligible_of_eventuallyLE ?_
    (scaled rowPolynomial (scaled (OuterLWE.factor + 2) (preserve h FreeSet.decay)))
  filter_upwards [h,IntervalCover.eventually_ready] with i hi he
  rw [rowPolynomial_eval]
  exact ENNReal.ofReal_le_ofReal
    (OuterLWE.loss_bound i he ((FreeSet.below_outer _).trans hi.1) le_rfl)

theorem small (h : Scale a f) :
    negligible (fun i ↦ ENNReal.ofReal (loss i (f i))) := by
  have hr := scaled rowPolynomial (preserve h DiscreteGaussianTail.half_pow_negligible)
  simpa only [loss,rowPolynomial_eval,Polynomial.eval_add,Polynomial.eval_ofNat] using
    negligible_ofReal_add (negligible_ofReal_add (scaled (rowPolynomial+2) (motion h)) hr) hr

end

end FormalProof4FHE.LWE.GSWOneCircular.ReindexedBlock
