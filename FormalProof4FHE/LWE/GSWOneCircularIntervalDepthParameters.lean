import FormalProof4FHE.LWE.GSWOneCircularNativeJointSecurity
import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverReusable

/-! # Repeated square roots and the reusable GSW noise budget -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalDepth
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot grows smaller square_bound poly_mono index_negligible)
open NativeBlock (Price)
open NativeResize (gates movement liftTest)
open IntervalCover (radiusAt)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## Repeated square-root indices for one fixed reusable GSW family -/

section

/-- The depth belongs to the reduction. The fresh sampler is independent of it. -/
def idx : ℕ → ℕ → ℕ
  | 0, i => i
  | t+1, i => idx t (atRoot i)

theorem tends (t : ℕ) : Tendsto (idx t) atTop atTop := by
  induction t with
  | zero => exact tendsto_id
  | succ t ih => exact ih.comp grows

theorem below (t : ℕ) : ∀ᶠ i in atTop, idx t i ≤ i := by
  induction t with
  | zero => exact Eventually.of_forall fun _ ↦ le_rfl
  | succ t ih =>
    filter_upwards [smaller,grows.eventually ih] with i hi ht
    exact ht.trans hi

theorem keep (t : ℕ) {f : ℕ → ℝ≥0∞} (hf : negligible f) :
    negligible (fun i ↦ f (idx t i)) := by
  induction t with
  | zero => exact hf
  | succ t ih => exact index_negligible ih

theorem lower (t i : ℕ) : i ≤ idx t i ^ (2^t) := by
  induction t generalizing i with
  | zero => simp [idx]
  | succ t ih =>
    rw [idx,pow_succ,pow_mul]
    exact le_trans (show i ≤ atRoot i ^ 2 by have := square_bound i; omega)
      (Nat.pow_le_pow_left (ih _) 2)

noncomputable def budget (t : ℕ) (P : Polynomial ℕ) := P.comp (Polynomial.X^(2^t))

theorem budget_le (t i : ℕ) (P : Polynomial ℕ) : P.eval i ≤ (budget t P).eval (idx t i) := by
  rw [budget,Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X]
  exact poly_mono P (lower t i)

theorem upper (t : ℕ) :
    ∃ c : ℕ, ∀ i : ℕ, (idx t i + 1) ^ (2^t) ≤ c * (i+1) := by
  induction t with
  | zero => exact ⟨1,fun i ↦ by simp [idx]⟩
  | succ t ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c^2*16,fun i ↦ ?_⟩
    rw [idx,pow_succ,pow_mul,mul_assoc]
    refine (Nat.pow_le_pow_left (hc _) 2).trans ?_
    rw [mul_pow]
    apply Nat.mul_le_mul_left
    have hi := Nat.le_sqrt.mp (le_refl (Nat.sqrt i))
    unfold atRoot
    nlinarith [sq_nonneg (Nat.sqrt i - 1 : ℤ)]

theorem few (t b : ℕ) (ht : 5*b < 2^t) :
    ∀ᶠ i in atTop, (2 * dimension (idx t i))^b ≤ i := by
  obtain ⟨c,hc⟩ := upper t
  filter_upwards [eventually_ge_atTop 1,(tends t).eventually
    (eventually_ge_atTop (4^b * c * 2))] with i hi hu
  rw [Correction.Worst.Padding.dim_formula,← mul_assoc,show (2:ℕ)*2 = 4 from rfl,mul_pow,← pow_mul]
  have hp : 0 < idx t i + 1 := by omega
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = 4^b * (idx t i + 1) ^ (5*b+1) := by rw [pow_succ,mul_assoc]
    _ ≤ 4^b * (idx t i + 1) ^ (2^t) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp ht)
    _ ≤ 4^b * (c * (i+1)) := Nat.mul_le_mul_left _ (hc i)
    _ ≤ (4^b*c*2)*i := by
      rw [← mul_assoc,mul_assoc (4^b*c)]
      exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := by rw [mul_comm i]; exact Nat.mul_le_mul_right _ (by omega)

end

/-! ## The lift fits the fixed interval at every constant depth -/

section

variable (t k : ℕ)
local notation "j" => idx t k
local notation "D" => dimension (idx t k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => count (idx t k)
local notation "V" => modulus (idx t k)
local notation "q" => modulus k
local notation "w" => width (idx t k)
local notation "W" => width k
local notation "B" => narrowPrecision (idx t k)
local notation "U" => (2 : ℕ)^(width k - width (idx t k))
local notation "ok" => idx t k ≤ k

theorem split_modulus (hk : ok) : q = U * V := by
  have h : w ≤ W := Nat.pow_le_pow_left (Nat.succ_le_succ hk) _
  rw [show q = 2^W by unfold modulus; rfl,show V = 2^w by unfold modulus; rfl,
    ← pow_add,Nat.sub_add_cancel h]

noncomputable def loss :=
  Reduction.loss M (radiusAt k) (retries k) (movement D R U B)

noncomputable def overhead : Polynomial ℕ := NativeResize.allowance * (2*IntervalCover.poly)

theorem shift_bound (hk : ok) (ha : IntervalCover.Ready k) :
    movement D R U B * 2^j ≤ overhead.eval k * radiusAt k := by
  have hc : R ≤ M := by simpa only [rowPolynomial_eval] using poly_mono rowPolynomial hk
  have hn : D ≤ N := by simpa only [size_eq] using poly_mono size hk
  have ht : B ≤ (k+1)^4 := Nat.pow_le_pow_left (Nat.succ_le_succ hk) _
  have hp : 1+R*B+D ≤ NativeResize.allowance.eval k := by
    simp only [NativeResize.allowance,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_one,Polynomial.eval_X,size_eq,rowPolynomial_eval]
    gcongr
  have hu : U * 2^j ≤ q := by
    rw [split_modulus t k hk,show V = 2^w by unfold modulus; rfl]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      ((Nat.le_succ j).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)))
  rw [show movement D R U B = (1+R*B+D)*U by unfold movement; ring,
    mul_assoc,overhead,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_ofNat,mul_assoc]
  refine Nat.mul_le_mul hp (hu.trans ?_)
  rw [← IntervalCover.radius_factor ha]
  exact Nat.mul_le_mul_right _ (IntervalCover.factor_bounds k).2

theorem loss_bound (hk : ok) (ha : IntervalCover.Ready k) :
    loss t k ≤ (M:ℝ) * (((overhead+2).eval k : ℕ) * (1/2:ℝ)^j) := by
  unfold loss Reduction.loss
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Polynomial.eval_add,Polynomial.eval_ofNat,Nat.cast_add,Nat.cast_ofNat,add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num)
    (by norm_num) (hk.trans ((Nat.le_succ k).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))))
      (by norm_num))
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  have h : movement D R U B * 2^j ≤ overhead.eval k * (2 * radiusAt k + 1) :=
    (shift_bound t k hk ha).trans (Nat.mul_le_mul_left _ (by omega))
  exact_mod_cast h

theorem loss_small : negligible (fun i ↦ ENNReal.ofReal (loss t i)) := by
  refine negligible_of_eventuallyLE ?_ (scaled rowPolynomial (scaled (overhead + 2)
    (keep t DiscreteGaussianTail.half_pow_negligible)))
  filter_upwards [below t,IntervalCover.eventually_ready] with i hi ha
  rw [rowPolynomial_eval]
  exact ENNReal.ofReal_le_ofReal (loss_bound t i hi ha)

end

/-! ## Hash and gate estimates at the reduced dimension -/

section

variable (t k : ℕ)
local notation "j" => idx t k
local notation "D" => dimension (idx t k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => count (idx t k)
local notation "V" => modulus (idx t k)
local notation "w" => width (idx t k)
local notation "W" => width k
local notation "ok" => idx t k ≤ k

open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
noncomputable def hashCost := (M:ℝ) * (1/2:ℝ)^j

theorem hash_bound {x : ℕ} (h : x ≤ V^(D+1)) : Recycle.cost R M x ≤ hashCost t k := by
  have hh : x * 2^(2*j) ≤ 2^R := by
    refine (Nat.mul_le_mul_right _ h).trans ((masking_cardinality_margin j).trans ?_)
    apply Nat.pow_le_pow_right (by decide)
    unfold count errorCount
    omega
  have hu : (x:ℝ) * (2:ℝ)^(2*j) ≤ 2^R := by exact_mod_cast hh
  unfold hashCost Recycle.cost
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_trans (div_le_self (Real.sqrt_nonneg _) (by norm_num : (1:ℝ) ≤ 2))
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [← pow_mul,mul_comm j 2,div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact hu

theorem hash_small : negligible (fun i ↦ ENNReal.ofReal (hashCost t i)) := by
  simpa only [hashCost,rowPolynomial_eval] using scaled rowPolynomial
    (keep t DiscreteGaussianTail.half_pow_negligible)

theorem gate_bound (hk : ok) (P : Polynomial ℕ) :
    gates D R M w W + P.eval k ≤ (budget t (NativeResize.overhead P)).eval j := by
  have hc : R ≤ M := by simpa only [rowPolynomial_eval] using poly_mono rowPolynomial hk
  have hn : D ≤ N := by simpa only [size_eq] using poly_mono size hk
  have hw : w ≤ W := Nat.pow_le_pow_left (Nat.succ_le_succ hk) _
  refine le_trans ?_ (budget_le t k (NativeResize.overhead P))
  have he : (NativeResize.overhead P).eval k = gates N M M W W + P.eval k := by
    simp only [NativeResize.overhead,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,
      Polynomial.eval_one,Polynomial.eval_ofNat,size_eq,rowPolynomial_eval]
    rfl
  rw [he]
  unfold gates adder
  gcongr

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalDepth
