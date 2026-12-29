import FormalProof4FHE.LWE.GSWOneCircularVoteCurveTransfer

/-! # Weak testing security and the polynomial cost of amplification -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TriangleWeak
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open scoped Topology

/-! ## An inverse polynomial lower bound on the sum of testing errors -/

section

/-- For a gap g of two acceptance rates this requires a non-negligible
sum of the two testing errors, in either orientation, at all large sizes. -/
def Weak (g : ℕ → ℝ) :=
  ∃ a : ℕ, ∀ᶠ i : ℕ in atTop, 1 ≤ (i:ℝ)^a * (1 - g i)

theorem avoids {g ε : ℕ → ℝ} (h : Weak g) (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    ∀ᶠ i in atTop, ε i < 1 - g i := by
  obtain ⟨a,ha⟩ := h
  filter_upwards [ha, IntervalDepth.uniform_rate he a, eventually_ge_atTop 1] with i hi ht hk
  have hm : 1 ≤ (i:ℝ) := by exact_mod_cast hk
  have hl : (i:ℝ)^a * ε i < 1 := by
    refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans ht) ?_
    rw [div_lt_iff₀ (by positivity)]
    linarith
  exact lt_of_mul_lt_mul_left (hl.trans_le hi) (by positivity)

theorem of_small {g : ℕ → ℝ} (hg : negligible (fun i ↦ ENNReal.ofReal (g i))) : Weak g := by
  refine ⟨1,?_⟩
  filter_upwards [IntervalDepth.uniform_rate hg 1, eventually_ge_atTop 2] with i hi hk
  have hm : 2 ≤ (i:ℝ) := by exact_mod_cast hk
  have hl : (i:ℝ)^1 * g i ≤ 1 := by
    refine le_trans ((mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans hi) ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [mul_sub,mul_one,pow_one]
  linarith

theorem multiply {f : ℕ → ℝ} {u : ℕ → ℕ} (P : Polynomial ℕ) (h : ∀ i, u i ≤ P.eval i)
    (hf : negligible (fun i ↦ ENNReal.ofReal (f i))) :
    negligible (fun i ↦ ENNReal.ofReal ((u i:ℝ) * f i)) := by
  have hx : negligible (fun i ↦ ENNReal.ofReal (max (f i) 0)) := by
    simpa using hf
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_) (scaled P hx)
  refine (mul_le_mul_of_nonneg_left (le_max_left (f i) 0) (Nat.cast_nonneg (u i))).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h i) (le_max_right _ _)

end

/-! ## The logarithmic depth schedule and its total cost -/

section

variable (k r : ℕ)

def bits := (PrecisionBudget.span k + 1)*(r+1)
def levels := 5 * bits k r

noncomputable def cap : Polynomial ℕ := (2*(Polynomial.X+1))^(15*(r+1))

theorem lower : (k+1)^(r+1) ≤ 2^(bits k r) := by
  rw [bits,pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k+1)).le _

theorem upper : 5^(levels k r) ≤ (cap r).eval k := by
  have h₀ : 2^(PrecisionBudget.span k+1) ≤ 2*(k+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))
  refine le_trans (Nat.pow_le_pow_left (show 5 ≤ 2^3 by decide) _) ?_
  simp only [cap,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,
    Polynomial.eval_add,Polynomial.eval_one]
  rw [← pow_mul, show 3 * levels k r = (PrecisionBudget.span k+1)*(15*(r+1)) by
    unfold levels bits; ring, pow_mul]
  exact Nat.pow_le_pow_left h₀ _

noncomputable def drift := 2 * 2^(levels k r) * IntervalTriangle.cost k
noncomputable def tail := (1/2:ℝ)^(2^(bits k r))
noncomputable def error := drift k r + tail k r

theorem drift_small : negligible (fun i ↦ ENNReal.ofReal (drift i r)) := by
  have h (i : ℕ) : 2^(levels i r) ≤ (cap r).eval i :=
    (Nat.pow_le_pow_left (by decide : 2 ≤ 5) _).trans (upper i r)
  have hh := multiply (cap r) h IntervalTriangle.small_cost
  simpa only [drift,mul_assoc,Nat.cast_pow,Nat.cast_ofNat,← two_mul] using!
    negligible_ofReal_add hh hh

theorem tail_small : negligible (fun i ↦ ENNReal.ofReal (tail i r)) := by
  have h : ENNReal.ofReal (1/2) < 1 := by norm_num
  refine negligible_of_le (fun i ↦ ?_) (negligible_pow_of_lt_one h)
  rw [tail, ENNReal.ofReal_pow (by norm_num)]
  refine pow_le_pow_of_le_one zero_le h.le ?_
  exact (Nat.le_succ i).trans ((Nat.le_self_pow (Nat.succ_ne_zero r) _).trans (lower i r))

theorem error_small : negligible (fun i ↦ ENNReal.ofReal (error i r)) :=
  negligible_ofReal_add (drift_small r) (tail_small r)

theorem cutoff {f : ℕ → ℝ} (h : ∀ i, 0 ≤ f i)
    (hb : ∀ a, ∀ᶠ i in atTop, f i / 2 ≤ (1/2:ℝ)^(bits i a)) :
    negligible (fun i ↦ ENNReal.ofReal (f i)) := by
  rw [negligible_ofReal_iff h]
  intro a
  have ht : Tendsto (fun i : ℕ ↦ 2 / (i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun i ↦ mul_nonneg (by positivity) (h i)) ?_ ht
  filter_upwards [hb a,eventually_ge_atTop 1] with i hi hk
  change (i:ℝ)^a * f i ≤ 2 / (i:ℝ)
  have hm := (Nat.pow_le_pow_left (Nat.le_succ i) (a+1)).trans (lower i a)
  rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul] at hi
  rw [le_div_iff₀ (by positivity),mul_right_comm,← pow_succ,mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (h i)) hi

end

end FormalProof4FHE.LWE.GSWOneCircular.TriangleWeak
