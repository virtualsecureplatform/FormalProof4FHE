import FormalProof4FHE.LWE.GSWOneCircularColorTest

/-! # Uniform bounds for the low-order part of any observer -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Internal.Shuffle
open Interaction

variable {n : ℕ}

theorem inversion (F : Groups n → ℝ) (U : Groups n) :
    coeff F U = ∑ W ∈ U.powerset, (-1:ℝ)^W.card * F (U \ W) := by
  have he (X : Groups n) : F X =
      ∑ V : Groups n, if V ⊆ X then coeff F V else 0 := by
    rw [Interaction.expand F X]
    simp [monomialAt]
  simp_rw [he, Finset.mul_sum]
  rw [Finset.sum_comm]
  have ht (V : Groups n) :
      (∑ W ∈ U.powerset, (-1:ℝ)^W.card * (if V ⊆ U \ W then coeff F V else 0)) =
        if V = U then coeff F V else 0 := by
    have hh := congrArg (fun x ↦ x * coeff F V) (Color.cancel V U)
    simpa only [Finset.sum_mul, ite_mul, zero_mul, one_mul, mul_ite, mul_zero] using hh
  simp_rw [ht]
  simp

theorem coeff_bound (F : Groups n → ℝ) (h : ∀ R, |F R| ≤ 1) (A : Groups n) :
    |coeff F A| ≤ (2:ℝ)^A.card := by
  rw [inversion]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (s := A.powerset) (g := fun _ ↦ (1:ℝ)) (fun W _ ↦ ?_)).trans
    (by simp)
  simpa [abs_mul] using h (A \ W)

theorem value_bound {q d : ℕ} [NeZero q] (a : ℕ) (χ : ProbComp (ZMod q))
    (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)
    (A : Groups (d.choose 2)) : |Color.value a χ K A| ≤ 1 := by
  have hp (P : ProbComp Bool) : (Pr[= true | P]).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  unfold Color.value Half.signed
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (hp _),
    (sub_le_self _ ENNReal.toReal_nonneg).trans (hp _)⟩

def small (n h : ℕ) := Finset.univ.filter fun A : Groups n ↦ A.card ≤ h

theorem small_card (n h : ℕ) : (small n h).card ≤ (n+1)^h := by
  induction h with
  | zero =>
    have he : small n 0 = {∅} := by ext; simp [small]
    simp [he]
  | succ h ih =>
    have hs : small n (h+1) ⊆ small n h ∪ Finset.univ.powersetCard (h+1) := by
      intro A
      simp [small]
      omega
    refine ((Finset.card_le_card hs).trans (Finset.card_union_le _ _)).trans ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, pow_succ, mul_add, mul_one,
      add_comm _ ((n+1)^h)]
    refine Nat.add_le_add ih ((Nat.choose_le_pow _ _).trans ?_)
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)

theorem small_mass (F : Groups n → ℝ) (hf : ∀ R, |F R| ≤ 1) (h : ℕ) :
    ∑ A ∈ small n h, |coeff F A| ≤ (((n:ℝ)+1)*2)^h := by
  refine (Finset.sum_le_sum (s := small n h) (g := fun _ ↦ (2:ℝ)^h) (fun A ha ↦
    (coeff_bound F hf A).trans (pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp ha).2))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast small_card n h) (by positivity)

end FormalProof4FHE.LWE.GSWOneCircular.Internal.Shuffle
