import FormalProof4FHE.LWE.GSWOneCircularBinomial

/-! # An explicit randomized test for a signed sum of hybrid gaps -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Extrapolate
open BinaryGuessCheck

variable {α : Type}

noncomputable def score (S : ProbComp α) (A : α → ProbComp Bool) :=
  (Pr[= true | S >>= A]).toReal

noncomputable def delta (S U : ProbComp α) (A : α → ProbComp Bool) :=
  score S A - score U A

theorem delta_draw {N : ℕ} [NeZero N] (S U : ProbComp α)
    (T : Fin N → α → ProbComp Bool) :
    delta S U (draw T) = (∑ i, delta S U (T i)) / N := by
  unfold delta score draw
  rw [probOutput_bind_bind_swap S, probOutput_bind_bind_swap U,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal, Fintype.card_fin,
    Finset.sum_sub_distrib, sub_div]

def signed (t : ℕ) (A B : α → ProbComp Bool) (x : α) :=
  if t % 2 = 0 then signedChoice (A x) (B x) else signedChoice (B x) (A x)

theorem delta_signed (S U : ProbComp α) (t : ℕ) (A B : α → ProbComp Bool) :
    delta S U (signed t A B) = (-1 : ℝ)^t * (delta S U A - delta S U B) / 2 := by
  have h (X : ProbComp α) (P Q : α → ProbComp Bool) :
      score X (fun x ↦ signedChoice (P x) (Q x)) =
        (score X P + 1 - score X Q) / 2 := by
    unfold score
    rw [probOutput_congr rfl (evalDist_bind_signedChoice X P Q), probOutput_true_signedChoice]
  unfold delta signed
  by_cases he : t % 2 = 0
  · have ht : Even t := Nat.even_iff.mpr he
    simp only [he, ite_true, h, ht.neg_one_pow]
    ring
  · have ht : Odd t := Nat.odd_iff.mpr (by omega)
    simp only [he, ite_false, h, ht.neg_one_pow]
    ring

local instance central (r : ℕ) : NeZero (Nat.centralBinom r) := ⟨Nat.centralBinom_ne_zero r⟩

def sample (r : ℕ) (T : ℕ → α → ProbComp Bool) (B : α → ProbComp Bool) :=
  draw fun i : Fin (2*r+1) ↦ Binomial.sampleAt (2*r) r (by omega) fun j ↦
    if j.val < Binomial.binom (2*r) i.val then signed (2*r-i.val) (T i.val) B else fun _ ↦ pure false

theorem delta_sample (S U : ProbComp α) (r : ℕ) (T : ℕ → α → ProbComp Bool)
    (B : α → ProbComp Bool) :
    delta S U (sample r T B) =
      (∑ i ∈ Finset.range (2*r+1), weight r i * (delta S U (T i) - delta S U B)) /
        (Nat.centralBinom r : ℝ) / 2 / ((2*r+1 : ℕ) : ℝ) := by
  have hz : delta S U (fun _ ↦ pure false) = 0 := by simp [delta, score]
  let _ : NeZero ((2*r).choose r) := central r
  unfold sample
  rw [delta_draw, Finset.sum_fin_eq_sum_range]
  congr 1
  rw [Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [dite_eq_left (Finset.mem_range.mp hi), Binomial.sampleAt_eq, Binomial.correct, delta_draw]
  simp only [apply_ite (delta S U), hz, delta_signed]
  rw [← Finset.sum_filter, Finset.sum_const, Fin.card_filter_val_lt,
    ← Nat.centralBinom_eq_two_mul_choose r, min_eq_right (Nat.choose_le_centralBinom i r), nsmul_eq_mul]
  unfold weight
  ring

end FormalProof4FHE.LWE.GSWOneCircular.Extrapolate
