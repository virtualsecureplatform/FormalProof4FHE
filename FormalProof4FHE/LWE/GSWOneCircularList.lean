import FormalProof4FHE.LWE.GSWOneCircularDecode

/-! # Removing the secret-dependent advice by a uniform guess -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Span
open BoundedMoment Prediction

theorem expectation_miss {A : Type} [Fintype A] [DecidableEq A] (P : ProbComp A) (x : A) :
    expectation P (miss x) = 1 - (Pr[= x | P]).toReal := by
  have h := expectation_add P (miss x) (fun y ↦ if y = x then 1 else 0)
  have he (y : A) : miss x y + (if y = x then 1 else 0) = (1:ℝ) := by
    unfold miss; split <;> norm_num
  simp only [he, expectation_const] at h
  have ht : expectation P (fun y ↦ if y = x then 1 else 0) = (Pr[= x | P]).toReal := by
    simp [expectation]
  linarith

theorem mean_eq (P : ProbComp Bool) :
    meanVote P = 2 * (Pr[= true | P]).toReal - 1 := by
  simp only [meanVote, expectation, Fintype.sum_bool, vote, ite_true, Bool.false_eq_true,
    ite_false, Int.cast_one, Int.cast_neg]
  rw [probOutput_false_eq_sub, show Pr[⊥ | P] = 0 by simp, tsub_zero, ENNReal.toReal_sub_of_le probOutput_le_one ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one]
  ring

theorem mean_le (P : ProbComp Bool) : (meanVote P)^2 ≤ 1 := by
  have h : (Pr[= true | P]).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  rw [mean_eq]
  nlinarith [ENNReal.toReal_nonneg (a := Pr[= true | P])]

variable {G : Type} [AddCommGroup G] [Fintype G] [SampleableType G]
  (m : ℕ) (F : G → ProbComp Bool) (L : G →+ F₂)
  {d : ℕ} (basis : Fin d → G) (s : Bits d)

abbrev Advice (m : ℕ) := Seed F₂ m × Bool

def recover : ProbComp (Bits d) := do
  let R ← $ᵗ Seed G m
  let g ← $ᵗ Advice m
  decode m F basis R g.1 g.2

theorem guesses : Fintype.card (Advice m) = 4 * 2^m := by
  simp only [Advice, Seed, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, F₂, ZMod.card]
  ring

theorem one_guess {A : Type} (T : Advice m → ProbComp A) (x : A) (g : Advice m) :
    (Pr[= x | T g]).toReal ≤ (4 * 2^m : ℝ) * (Pr[= x | ($ᵗ Advice m) >>= T]).toReal := by
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal T x, guesses,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
  exact Finset.single_le_sum (f := fun y ↦ (Pr[= x | T y]).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ g)

theorem remove_advice (o : Bool) :
    (Pr[= s | idealDecode m F L basis o]).toReal ≤
      (4 * 2^m : ℝ) * (Pr[= s | recover m F basis]).toReal := by
  unfold idealDecode recover
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal, ← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (by positivity)
  intro R _
  exact one_guess m (fun g ↦ decode m F basis R g.1 g.2) s (guess m L R,o)

theorem recovery_bound (hs : ∀ i, L (basis i) = code (s i)) :
    (bias F L)^2 ≤ d / (2:ℝ)^m + (4 * 2^m : ℝ) * (Pr[= s | recover m F basis]).toReal := by
  let o := decide (0 ≤ bias F L)
  have h := simultaneous m F L basis s o hs rfl
  rw [expectation_miss] at h
  have hμ : (bias F L)^2 ≤ 1 := mean_le _
  have hi := mul_le_mul_of_nonneg_right hμ
    (show 0 ≤ (Pr[= s | idealDecode m F L basis o]).toReal from ENNReal.toReal_nonneg)
  linarith [remove_advice m F L basis s o]

end FormalProof4FHE.LWE.GSWOneCircular.Span
