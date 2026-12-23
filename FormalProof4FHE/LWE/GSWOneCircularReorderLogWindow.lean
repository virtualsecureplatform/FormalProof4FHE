import FormalProof4FHE.LWE.GSWOneCircularReorderPrune

/-! # A logarithmic choice of block parameter for the original key -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

open Interaction

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

open Filter
open scoped Topology

def logWidth (k : ℕ) := Nat.log 2 (k+1) + 1

theorem log_fit (k : ℕ) : logWidth k ≤ k+1 :=
  (Nat.lt_two_pow_self (n := Nat.log 2 (k+1))).trans_le
    (Nat.pow_log_le_self 2 (Nat.succ_ne_zero k))

theorem log_large : ∀ᶠ k in atTop, 2 ≤ logWidth k := by
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) (by simp; omega))

theorem log_decay :
    negligible (fun k ↦ ENNReal.ofReal ((1/2:ℝ)^reach (logWidth k))) := by
  rw [negligible_ofReal_iff (fun _ ↦ by positivity)]
  intro b
  have hs : Tendsto (fun k : ℕ ↦ 1 / ((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun k : ℕ ↦ show (k:ℝ) ≤ k + 1 by linarith) tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hs
  filter_upwards [eventually_ge_atTop (2^(2^(b+1)))] with k hk
  have ht : 2^(b+1) ≤ Nat.log 2 (k+1) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hb : b+1 ≤ Nat.log 2 (logWidth k) :=
    Nat.le_log_of_pow_le (by decide) (ht.trans (Nat.le_succ _))
  have he : k^b * (k+1) ≤ 2^reach (logWidth k) := by
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ k) b)).trans ?_
    rw [← pow_succ]
    refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self Nat.one_lt_two (k+1)).le _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hb)
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast he

def logSize (k : ℕ) := spanSize k (logWidth k)

theorem log_le (k : ℕ) : logSize k ≤ dimension k := by
  rw [full_span]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (log_fit k) _)

theorem pruning_decay (F : ∀ k, Groups (dimension k) → ℝ) :
    negligible (fun k ↦ ENNReal.ofReal |pooled (logWidth k) (logSize k) (F k) -
      retained (F k) (logWidth k) (logSize k)|) := by
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul log_decay
    ((Flip.Original.size + 1) * (Polynomial.X + 1)^8))
  filter_upwards [log_large] with k hk
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,Flip.Original.size_eq,
    Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
    Nat.cast_mul,Nat.cast_pow]
  refine ENNReal.ofReal_le_ofReal ((prune (F k) hk (log_le k)).trans ?_)
  gcongr
  exact log_fit k

variable (D : ∀ k, ViewObserver k) (y : ∀ k, Bits (dimension k))

noncomputable def surviving (k : ℕ) :=
  retained (responseTable k (D k) (y k)) (logWidth k) (logSize k)

theorem surviving_iff {P : Polynomial ℕ} (hd : Small D P) (hl : Hard cubic) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |surviving D y k|) := by
  let F := fun k ↦ responseTable k (D k) (y k)
  let H := fun k ↦ pooled (logWidth k) (logSize k) (F k)
  simp_rw [fun k ↦ response_eq D k (y k)]
  refine Iff.trans (Internal.Shuffle.transfer (fun k ↦ F k ∅) H ?_)
    (Internal.Shuffle.transfer H _ (pruning_decay F))
  obtain ⟨b,hb,hu⟩ := uniform_pool P hl
  refine negligible_of_eventuallyLE ?_ hb
  filter_upwards [log_large] with k hk
  exact ENNReal.ofReal_le_ofReal (hu k _ hk (log_fit k) _ (hd k) (y k))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
