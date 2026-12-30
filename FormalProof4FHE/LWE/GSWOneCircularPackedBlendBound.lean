import FormalProof4FHE.LWE.GSWOneCircularPadDisclosureSecurity

/-! # Controlling the empty selection in the interpolation -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PackedBlend
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open Interaction (Groups)

/-! ## Separating the empty set from Chebyshev interpolation -/

section
variable {n t : ℕ} {ε : ℝ}

def steps (t : ℕ) := 8 * (Nat.log 2 t + 1) + 1
def draws (t : ℕ) := t^2 * steps t

theorem growth (t : ℕ) : 2*t^8 ≤ 2^steps t := by
  have ht : t ≤ 2^(Nat.log 2 t + 1) := (Nat.lt_pow_succ_log_self (by decide) t).le
  rw [steps,pow_succ 2,mul_comm 8,pow_mul,mul_comm ((2 ^ _) ^ 8) 2]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)

theorem suppression (hn : draws t ≤ n) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (h : 2 ≤ (t:ℝ)^2*x) : (1-x)^n * (2*t^8:ℝ) ≤ 1 := by
  have hx0 : 0 ≤ 1-x := sub_nonneg.mpr hx.2
  have hx1 : 1-x ≤ 1 := sub_le_self _ hx.1
  have hs : (1-x)^(t^2) * 2 ≤ 1 := by
    have hm := one_add_mul_le_pow (show -2 ≤ x by linarith [hx.1]) (t^2)
    rw [Nat.cast_pow] at hm
    refine (mul_le_mul_of_nonneg_left (show 2 ≤ (1+x)^(t^2) by linarith)
      (pow_nonneg hx0 _)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg hx0 (by linarith [hx.1])) (by nlinarith [sq_nonneg x])
  have he : 2*(t:ℝ)^8 ≤ (2:ℝ)^steps t := by exact_mod_cast growth t
  refine (mul_le_mul (pow_le_pow_of_le_one hx0 hx1 hn) he (by positivity)
    (pow_nonneg hx0 _)).trans ?_
  rw [draws,pow_mul,← mul_pow]
  exact pow_le_one₀ (by positivity) hs

theorem forecast_bound (ht : 2 ≤ t) (g : ℝ → ℝ) (he : 0 ≤ ε)
    (hg : ∀ x ∈ Set.Icc (0:ℝ) 1, 2 ≤ (t:ℝ)^2*x → |g x| ≤ ε) :
    |forecast t g| ≤ (t:ℝ)^8 * ε := by
  unfold forecast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (reach t + 1), |lag (reach t) (edgePoint t) i| * ε := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul,mul_comm]
      obtain ⟨hx,hy⟩ := rate ht _ (Polynomial.Chebyshev.node_mem_Icc (n := reach t) (i := i))
      exact mul_le_mul_of_nonneg_left (hg _ hx hy) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul,edgePoint,total_lag]
      exact mul_le_mul_of_nonneg_right
        (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.growth ht) he

end

/-! ## The empty selection contributes at most half the original score -/

section
variable {n t : ℕ} {ε δ : ℝ}

theorem blend_bound (ht : 2 ≤ t) (hn : draws t ≤ n) (f : Groups n → ℝ)
    (he : 0 ≤ ε) (hf : ∀ S, S.Nonempty → |f S| ≤ ε)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hc : 2 ≤ (t:ℝ)^2*x) :
    |blend f x| ≤ ε + |f ∅| / (2*t^8:ℝ) := by
  have ht0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hp (S : Groups n) : 0 ≤ massAt x S :=
    mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ S, (massAt x S * ε + if S = ∅ then massAt x S * |f ∅| else 0) := by
      refine Finset.sum_le_sum fun S _ ↦ ?_
      rw [abs_mul,abs_of_nonneg (hp _)]
      by_cases hs : S = ∅
      · rw [hs,ite_eq_left rfl]
        exact le_add_of_nonneg_left (mul_nonneg (hp _) he)
      rw [ite_eq_right hs,add_zero]
      exact mul_le_mul_of_nonneg_left (hf _ (Finset.nonempty_iff_ne_empty.mpr hs)) (hp _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,sum_mass,one_mul,Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ _),massAt,Finset.card_empty,pow_zero,one_mul,tsub_zero]
      refine add_le_add le_rfl ((le_div_iff₀ (by positivity)).mpr ?_)
      rw [mul_right_comm]
      exact mul_le_of_le_one_left (abs_nonneg _) (suppression hn x hx hc)

theorem predict (ht : 2 ≤ t) (hn : draws t ≤ n) (f : Groups n → ℝ)
    (he : 0 ≤ ε) (hf : ∀ S, S.Nonempty → |f S| ≤ ε) :
    |forecast t (blend f)| ≤ (t:ℝ)^8 * ε + |f ∅| / 2 := by
  have ht0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  refine (forecast_bound ht _ (by positivity) (blend_bound ht hn f he hf)).trans_eq ?_
  rw [mul_add]
  congr 1
  field_simp

theorem tail (ht : 2 ≤ t) (hn : draws t ≤ n) (f : Groups n → ℝ)
    (he : 0 ≤ ε) (hf : ∀ S, S.Nonempty → |f S| ≤ ε) :
    |f ∅| ≤ 2 * (|remainder t f| + (t:ℝ)^8 * ε) ∧
      |remainder t f| ≤ 2 * |f ∅| + (t:ℝ)^8 * ε := by
  have ha := predict ht hn f he hf
  rw [← breakdown] at ha
  constructor
  · linarith [abs_sub_abs_le_abs_sub (f ∅) (remainder t f)]
  have hh := abs_sub_abs_le_abs_sub (remainder t f) (f ∅)
  rw [abs_sub_comm (remainder t f)] at hh
  linarith [abs_nonneg (f ∅)]

def Reproduced (t : ℕ) (f : Groups n → ℝ) := forecast t (blend f) = f ∅

theorem bound (ht : 2 ≤ t) (hn : draws t ≤ n) (f g : Groups n → ℝ)
    (he : 0 ≤ ε) (hf : ∀ S, S.Nonempty → |f S| ≤ ε)
    (hg : Reproduced t g) (ha : ∀ S, |f S - g S| ≤ δ) :
    |f ∅| ≤ δ + 2 * ((t:ℝ)^8 * (ε + δ)) := by
  have hd := (abs_nonneg _).trans (ha ∅)
  have hh := predict ht hn g (add_nonneg he hd) (fun S hS ↦
    (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ (f S))).trans
      (by rw [abs_sub_comm,add_comm]; exact add_le_add (hf _ hS) (ha _)))
  rw [show forecast t (blend g) = g ∅ from hg] at hh
  linarith [abs_sub_abs_le_abs_sub (f ∅) (g ∅),ha ∅]

end

end FormalProof4FHE.LWE.GSWOneCircular.PackedBlend
