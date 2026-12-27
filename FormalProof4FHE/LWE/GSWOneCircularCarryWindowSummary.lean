import FormalProof4FHE.LWE.GSWOneCircularCarryWindowCounts

/-! # Savings sufficient to bound a summary of several mask digits -/

open scoped BigOperators Classical

namespace FormalProof4FHE.LWE.GSWOneCircular.CarryWindow

open Prediction (Bits)

/-! ## Combining the estimates for all classes of one summary -/

section

variable {n g : ℕ}
local notation "W" => Words n g

variable {I : Type} [Fintype I]
local notation "M" => (Fintype.card (Words n g):ℝ)
local notation "L" => (Fintype.card I:ℝ)
local notation "Tests" => Bits n → I → Digit g → ℝ

omit [Fintype I] in
noncomputable def part (code : W → I) (i : I) := Finset.univ.filter (fun x ↦ code x = i)

theorem part_sum (code : W → I) :
    (∑ i, ((part code i).card:ℝ)) = M := by
  rw [← Nat.cast_sum]
  unfold part
  apply congrArg Nat.cast
  exact (Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ code).trans (by simp)

omit [Fintype I] in
noncomputable def corr (code : W → I) (f : Tests) := 𝔼 s, |𝔼 x, f s (code x) (value x s)|

theorem distribute (code : W → I) (f : Tests) :
    corr code f * M ≤ ∑ i, total (part code i) (fun s ↦ f s i) := by
  unfold total corr
  rw [← Finset.expect_sum_comm,Finset.expect_mul]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [Fintype.expect_eq_sum_div_card,abs_div,abs_of_nonneg (by positivity : 0 ≤ M),
    div_mul_cancel₀ _ (by positivity),← Finset.sum_fiberwise Finset.univ code]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ congrArg abs ?_
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [(Finset.mem_filter.mp hx).2]

theorem square (code : W → I) (r : ℕ) {f : Tests} (hf : ∀ s i, Anti (f s i))
    (hu : ∀ s i a, |f s i a| ≤ 1) :
    (corr code f * M)^2 ≤ M * (2^g * (L * volume n g (radius g r) + M * (1/2:ℝ)^r)) := by
  have he := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ ↦ Nat.cast_nonneg (α := ℝ) (part code i).card)
    (g := fun i ↦ (2:ℝ)^g * (volume n g (radius g r) + (part code i).card * (1/2:ℝ)^r))
    (fun _ _ ↦ by positivity)
    (fun i _ ↦ total_sq (part code i) r (fun s ↦ hf s i) (fun s ↦ hu s i))
  rw [part_sum,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,← Finset.sum_mul,part_sum] at he
  have h : 0 ≤ corr code f := Finset.expect_nonneg fun _ _ ↦ abs_nonneg _
  exact (pow_le_pow_left₀ (by positivity) (distribute code f) 2).trans he

end

/-! ## Required savings for the window summary -/

section

variable {n g : ℕ}
local notation "W" => Words n g

variable {I : Type} [Fintype I]
local notation "M" => (Fintype.card (Words n g):ℝ)
local notation "L" => (Fintype.card I:ℝ)
local notation "Tests" => Bits n → I → Digit g → ℝ

def precision (g t : ℕ) := (g+1)+2*t

def Fits (n g t l : ℕ) : Prop :=
  l * volume n g (radius g (precision g t)) * 2^precision g t ≤ Fintype.card (Words n g)

theorem normalize {a m l : ℝ} {g t : ℕ} (hm : 0 < m)
    (hl : l * 2^precision g t ≤ m)
    (h : (a*m)^2 ≤ m * (2^g * (l + m * (1/2:ℝ)^(precision g t)))) :
    a ≤ (1/2:ℝ)^t := by
  have he : l ≤ m * (1/2:ℝ)^precision g t := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    exact hl
  have he' : (2:ℝ)^(g+1) * (1/2:ℝ)^precision g t = ((1/2:ℝ)^t)^2 := by
    rw [precision,pow_add (1/2:ℝ),← mul_assoc,← mul_pow,show (2:ℝ)*(1/2) = 1 by norm_num,
      one_pow,one_mul,mul_comm 2 t,pow_mul]
  apply le_of_mul_le_mul_right _ hm
  refine le_of_sq_le_sq (h.trans ?_) (by positivity)
  calc
    _ ≤ m * (2^g * (m * (1/2:ℝ)^precision g t + m * (1/2:ℝ)^precision g t)) := by gcongr
    _ = _ := by rw [mul_pow,← he',pow_succ]; ring

theorem compressed (code : W → I) {t : ℕ} (hc : Fits n g t (Fintype.card I))
    {f : Tests} (hf : ∀ s i, Anti (f s i)) (hu : ∀ s i a, |f s i a| ≤ 1) :
    corr code f ≤ (1/2:ℝ)^t := by
  apply normalize (g := g) (m := M) (l := L * volume n g (radius g (precision g t)))
    (by positivity) _ (square code (precision g t) hf hu)
  exact_mod_cast hc

def saving (n g t : ℕ) : ℕ :=
  (Nat.log 2 (n+1) + 1 + (g+1)) * radius g (precision g t) + precision g t

theorem bits_fit {b t : ℕ} (h : b + saving n g t ≤ (g+1) * n) :
    Fits n g t (2^b) := by
  have hv : n * 2^(g+1) + 1 ≤ 2^(Nat.log 2 (n+1) + 1 + (g+1)) := by
    rw [pow_add 2 (Nat.log 2 (n+1) + 1) (g+1)]
    calc
      _ ≤ (n+1) * 2^(g+1) := by
        rw [add_mul,one_mul]
        gcongr
        exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1)).le
  unfold Fits volume
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _))) ?_
  simp only [Words,Digit,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  rw [← pow_mul,← pow_add,← pow_add,← pow_mul,add_assoc]
  exact Nat.pow_le_pow_right (by decide) h

end

end FormalProof4FHE.LWE.GSWOneCircular.CarryWindow
