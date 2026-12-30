import FormalProof4FHE.LWE.GSWOneCircularWindowBatchComparison
import FormalProof4FHE.LWE.GSWOneCircularPolynomialGapParameters
import FormalProof4FHE.LWE.GSWOneCircularSeedBudgetParameters

/-! # A degree bound approaching the square root of the key dimension -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WindowGap
open Finset

open Filter
open scoped FormalProof4FHE ENNReal
open Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open WindowBatch (Valid)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalCover (radiusAt)

open PrecisionBudget (span)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active
  (size_eq)
open scoped Topology

/-! ## Asymptotic degree bound for the active rows -/

section

def digits (k : ℕ) := 5*span k+7
def size (d : ℕ) := (48*d)^2
def mass (d : ℕ) := 2*size d + 1
def blocks (k d : ℕ) := (k+1)^5 / (3*mass d)
def Within (k d : ℕ) := 3*mass d ≤ (k+1)^5

def Slow (d : ℕ → ℕ) :=
  ∀ c : ℕ, ∀ᶠ i in atTop, c*(span i+1)*(d i+1)^2 ≤ (i+1)^5

def Long (t : ℕ → ℕ) :=
  ∀ c : ℕ, ∀ᶠ i in atTop, c*(span i+1) ≤ t i

theorem enough {d : ℕ → ℕ} (hd : Slow d) : Long (fun i ↦ blocks i (d i)) := by
  intro c
  filter_upwards [hd (13827*c)] with i hi
  have hx : 3*mass (d i) ≤ 13827*(d i+1)^2 := by
    unfold mass size
    nlinarith only [Nat.zero_le (d i),Nat.zero_le ((d i)^2)]
  refine (Nat.le_div_iff_mul_le (by unfold mass; positivity)).mpr ?_
  nlinarith only [Nat.mul_le_mul_left (c*(span i+1)) hx,hi]

theorem eventual {d : ℕ → ℕ} (hd : Slow d) : ∀ᶠ i in atTop, Within i (d i) := by
  filter_upwards [enough hd 1] with i hi
  have he : 1 ≤ (i+1)^5 / (3*mass (d i)) := by unfold blocks at hi; omega
  simpa only [one_mul,Within] using
    (Nat.le_div_iff_mul_le (by unfold mass; positivity)).mp he

theorem short : ∀ᶠ i in atTop, digits i ≤ (i+1)/2 := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (IntervalBits.band_small 1),
    (IntervalBits.log_grows.comp (tendsto_add_atTop_nat 1)).eventually
      (eventually_ge_atTop 11)] with i hi hl
  change 11 ≤ span i at hl
  rw [pow_one] at hi
  change (span i+1)^2 ≤ i+1 at hi
  unfold digits
  rw [Nat.le_div_iff_mul_le (by decide)]
  nlinarith

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "Q" => modulus k
local notation "W" => ((k+1) ^ 2)
local notation "L" => (K / 2)
local notation "b" => digits k

theorem active (hk : 1 ≤ k) (d : ℕ) :
    3*(blocks k d*(2*size d+1)+k) ≤ N := by
  have he : blocks k d * (3*mass d) ≤ K^5 := Nat.div_mul_le_self _ _
  have hu : 3*k ≤ K^5 := by
    refine le_trans («b» := K^2) (by nlinarith) (Nat.pow_le_pow_right (by omega) (by decide))
  rw [size_eq]
  unfold mass at he
  linarith only [he,hu]

theorem valid {j d : ℕ} (hl : b ≤ j) (hj : j ≤ W) (hd : Within k d) :
    Valid Q W j b (size d) d := by
  refine ⟨by unfold modulus; rfl,hl,hj,?_,?_⟩
  · refine le_trans («b» := N+1) ?_ (SeedBudget.sizeBound k)
    rw [size_eq]
    unfold Within mass at hd
    omega
  exact Nat.le_succ _

theorem standard {d : ℕ} (hl : b ≤ L) (hd : Within k d) :
    Valid Q W L b (size d) d :=
  valid k hl ((Nat.div_le_self _ _).trans (Nat.le_self_pow (by decide) _)) hd

end

end

/-! ## Negligible cost for superlogarithmically many blocks -/

section

theorem decay {u t : ℕ} (ht : 36*u ≤ t) : MajorityPeak.factor ^ t ≤ (1/2:ℝ)^u := by
  refine (pow_le_pow_of_le_one (by unfold MajorityPeak.factor; norm_num)
    (by unfold MajorityPeak.factor; norm_num) ht).trans ?_
  rw [pow_mul]
  apply pow_le_pow_left₀ (by unfold MajorityPeak.factor; positivity)
  have he : MajorityPeak.factor = 1 - 1/((36:ℕ):ℝ) := by unfold MajorityPeak.factor; norm_num
  rw [he]
  exact PolynomialGap.half 36 (by decide)

noncomputable def rateAt (k t : ℕ) := (2:ℝ)^(digits k+1) * MajorityPeak.factor ^ t

theorem power (k c t : ℕ) (ht : 36*(c+9)*(span k+1) ≤ t) :
    (k:ℝ)^c * rateAt k t * k ≤ 1 := by
  let l := (span k+1)*(c+1)
  have h₀ : k ≤ 2^(span k+1) :=
    (Nat.le_succ k).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k+1)).le
  have hk : (k:ℝ)^c * k ≤ 2^l := by
    rw [← pow_succ]
    unfold l
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h₀) _
  have h₁ : 36*(l+(digits k+1)) ≤ t := by
    unfold l digits
    nlinarith [Nat.zero_le (span k)]
  rw [mul_right_comm,rateAt,← mul_assoc]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hk (by positivity)) (decay h₁)
    (by unfold MajorityPeak.factor; positivity) (by positivity)).trans ?_
  rw [← pow_add,← mul_pow]
  norm_num

theorem rate_small {t : ℕ → ℕ} (ht : Long t) :
    negligible (fun i ↦ ENNReal.ofReal (rateAt i (t i))) := by
  rw [negligible_ofReal_iff (fun _ ↦ by unfold rateAt MajorityPeak.factor; positivity)]
  intro c
  have hu : Tendsto (fun i : ℕ ↦ (i:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall
    fun i ↦ by unfold rateAt MajorityPeak.factor; positivity) ?_ hu
  filter_upwards [ht (36*(c+9)),eventually_ge_atTop 1] with k hk hp
  change (k:ℝ)^c * rateAt k (t k) ≤ (k:ℝ)⁻¹
  rw [← one_div,le_div_iff₀ (by positivity)]
  exact power k c _ hk

noncomputable def price (k L t r : ℕ) :=
  WindowBatch.charge (count k) ((k+1)^2) L (digits k) t r (retries k) k

theorem nonneg (k L t r : ℕ) : 0 ≤ price k L t r := WindowBatch.charge_nonneg _ _ _ _ _ _ _ _

theorem small {t u r : ℕ → ℕ} (ht : Long t)
    (hr : negligible (fun i ↦ ENNReal.ofReal
      (Reduction.loss (count i) (r i) (retries i) (2^u i)))) :
    negligible (fun i ↦ ENNReal.ofReal (price i (u i) (t i) (r i))) := by
  have hr' := scaled (rowPolynomial * (Polynomial.X+1)^2) (rate_small ht)
  have hh := DiscreteGaussianTail.half_pow_negligible
  simpa only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,
    Polynomial.eval_X,rowPolynomial_eval,Nat.cast_mul,price,WindowBatch.charge,WindowBatch.cost,rateAt]
    using negligible_ofReal_add (negligible_ofReal_add hr hr') hh

end

/-! ## Choosing the first digit for each of the existing noise laws -/

section

theorem ordinary {t r : ℕ → ℕ} (ht : Long t) (hr : ∀ᶠ i in atTop, radius i ≤ r i) :
    negligible (fun i ↦ ENNReal.ofReal (price i ((i+1)/2) (t i) (r i))) := by
  refine small ht (negligible_of_le ?_ (PolynomialGap.small hr))
  intro i
  refine ENNReal.ofReal_le_ofReal ?_
  unfold PolynomialGap.charge PolynomialBatch.charge PolynomialBatch.cost
  have hf := CharacterShift.factor_nonneg ((i+1)/128)
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

def first (i : ℕ) := (i+1)^2 - IntervalBits.band i

theorem above : ∀ᶠ i in atTop, digits i ≤ first i := by
  filter_upwards [short,IntervalBits.band_small 1] with i h₀ h₁
  rw [pow_one] at h₁
  have hh : 2*i+1 ≤ (i+1)^2 := by nlinarith
  unfold first
  omega

theorem interval {t : ℕ → ℕ} (ht : Long t) :
    negligible (fun i ↦ ENNReal.ofReal (price i (first i) (t i) (radiusAt i))) :=
  small ht IntervalBits.loss_small

theorem degree (d : ℕ → ℕ)
    (hd : ∀ᶠ i in atTop, FreeSet.rounds i * (span i+1) * (d i+1)^2 ≤ (i+1)^5) :
    Slow d := by
  intro c
  filter_upwards [hd,FreeSet.growing.eventually (eventually_ge_atTop c)] with i hi hc
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)).trans hi

theorem square : Slow (fun i ↦ (i+1)^2) := by
  refine degree _ ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (IntervalBits.band_small 2),
    (IntervalBits.log_grows.comp (tendsto_add_atTop_nat 1)).eventually
      (eventually_ge_atTop 1)] with i hi hh
  change ((span i+1)^2)^2 ≤ i+1 at hi
  change 1 ≤ span i at hh
  have hr : FreeSet.rounds i ≤ span i + 1 := (Nat.log_le_self _ _).trans (Nat.le_succ _)
  have hs : (i+1)^2+1 ≤ 2*(i+1)^2 := by nlinarith
  have hx : 4 * (FreeSet.rounds i * (span i+1)) ≤ i+1 := by
    refine le_trans ?_ hi
    rw [sq ((span i+1)^2)]
    exact Nat.mul_le_mul (by nlinarith) (by rw [sq]; exact Nat.mul_le_mul_right _ hr)
  calc
    _ ≤ _ * (2*(i+1)^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
    _ = (4*(FreeSet.rounds i * (span i+1))) * (i+1)^4 := by ring
    _ ≤ (i+1) * (i+1)^4 := Nat.mul_le_mul_right _ hx
    _ = _ := by ring

def exampleDegree (i : ℕ) := Nat.sqrt ((i+1)^5 / (span i+1)^2)

theorem example_slow : Slow exampleDegree := by
  refine degree _ ?_
  filter_upwards [FreeSet.sparsity 1] with i hi
  have hr : 4 * FreeSet.rounds i ≤ span i+1 := by
    have hh : FreeSet.rounds i ≤ (FreeSet.rounds i)^3 := Nat.le_self_pow (by decide) _
    unfold FreeSet.amount at hi
    omega
  have hs : span i + 1 ≤ i + 1 := Nat.log_lt_self 2 (Nat.succ_ne_zero i)
  have he : (span i + 1)^2 ≤ (i+1)^5 :=
    (Nat.pow_le_pow_left hs _).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hp : 1 ≤ exampleDegree i := by
    rw [exampleDegree,Nat.le_sqrt,Nat.le_div_iff_mul_le (by positivity),one_mul,one_mul]
    exact he
  have hd : exampleDegree i ^ 2 * (span i+1)^2 ≤ (i+1)^5 := by
    rw [sq (exampleDegree i)]
    exact (Nat.le_div_iff_mul_le (by positivity)).mp (Nat.sqrt_le _)
  calc
    _ ≤ _ * (2 * exampleDegree i)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = exampleDegree i ^ 2 * ((4*FreeSet.rounds i)*(span i+1)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _
      (show (4*FreeSet.rounds i)*(span i+1) ≤ (span i+1)^2 by
        rw [sq]; exact Nat.mul_le_mul_right _ hr)).trans hd

end

end FormalProof4FHE.LWE.GSWOneCircular.WindowGap
