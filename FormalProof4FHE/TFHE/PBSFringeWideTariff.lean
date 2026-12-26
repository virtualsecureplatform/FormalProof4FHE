module
public import FormalProof4FHE.TFHE.PBSFringeSpend
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.FringeWide
open Double Triple.Dormant Fiber Smooth Rectangle Exposure

/-!
# Declining tariff, balance, and step-5 fee split for `PBSFringeWide`

With tight `Smooth.norm2 ≤ 1117 / 100` (`normal ≤ (1117 / 1600) * (2^21 / 2^i)`),
choosing `i = e + 22 + 2*j` and `k = e + 1 + t - 3*j` (`j ≤ 2`, `t = (x - d)/2`)
cancels `j` identically: `3*i + 2*k = 5*e + 68 + 2*t ≤ 5*e + 68 + (x - d)`,
with `i ≤ e + 26` and `balance 3030 ≤ balance 1 + 245 * 512`.
-/

def tierCost (c0 c1 n : ℕ) : ℕ :=
  (c0 * (n - 1) + c1 + 100 * (n - 1) - 1) / (100 * (n - 1))

private theorem tierCost_anti (c0 c1 : ℕ) {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    tierCost c0 c1 b ≤ tierCost c0 c1 a := by
  unfold tierCost
  have ha1 : 0 < a - 1 := by omega
  have hb1 : 0 < b - 1 := by omega
  have hd : 0 < 100 * (b - 1) := by omega
  rw [Nat.div_le_iff_le_mul_add_pred hd]
  have h1 := Nat.div_add_mod (c0 * (a - 1) + c1 + 100 * (a - 1) - 1) (100 * (a - 1))
  have h2 := Nat.mod_lt (c0 * (a - 1) + c1 + 100 * (a - 1) - 1) (show 0 < 100 * (a - 1) by omega)
  rw [Nat.mul_comm] at h1
  set q := (c0 * (a - 1) + c1 + 100 * (a - 1) - 1) / (100 * (a - 1))
  have hq_ge : c0 * (a - 1) + c1 ≤ q * (100 * (a - 1)) := by omega
  have hscale : (c0 * (a - 1) + c1) * (b - 1) ≤ q * (100 * (a - 1)) * (b - 1) :=
    Nat.mul_le_mul_right (b - 1) hq_ge
  have hmono : c1 * (a - 1) ≤ c1 * (b - 1) := Nat.mul_le_mul_left c1 (by omega)
  have hlin : (c0 * (b - 1) + c1) * (a - 1) ≤ q * (100 * (b - 1)) * (a - 1) := by
    nlinarith only [hscale, hmono]
  have hcancel : c0 * (b - 1) + c1 ≤ q * (100 * (b - 1)) :=
    Nat.le_of_mul_le_mul_right hlin ha1
  have hsub : c0 * (b - 1) + c1 + 100 * (b - 1) - 1 = c0 * (b - 1) + c1 + (100 * (b - 1) - 1) := by omega
  rw [hsub, Nat.mul_comm (100 * (b - 1)) q]
  exact Nat.add_le_add_right hcancel _

def tariff (n : ℕ) : ℕ :=
  if n ≤ 1 then 1000
  else min (tierCost 17872 51200 n) (min (tierCost 4468 409600 n) (tierCost 1117 3276800 n))

theorem declining : Antitone tariff := by
  intro a b hab
  unfold tariff
  by_cases ha : a ≤ 1
  · simp only [ha, ↓reduceIte]
    by_cases hb : b ≤ 1
    · simp only [hb, ↓reduceIte, le_rfl]
    · simp only [hb, ↓reduceIte]
      have h0 : tierCost 17872 51200 b ≤ 1000 :=
        (tierCost_anti 17872 51200 (by omega) (by omega : 2 ≤ b)).trans (by decide)
      exact (min_le_left _ _).trans h0
  · have hb : ¬(b ≤ 1) := by omega
    simp only [ha, hb, ↓reduceIte]
    exact min_le_min (tierCost_anti 17872 51200 (by omega) hab)
      (min_le_min (tierCost_anti 4468 409600 (by omega) hab)
                  (tierCost_anti 1117 3276800 (by omega) hab))

def balance : ℕ → ℕ
  | 0 => 0
  | n + 1 => balance n + tariff (n + 1)

theorem accumulate (x d : ℕ) :
    balance x + d * tariff (x + d) ≤ balance (x + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, balance, Nat.succ_mul, ← Nat.add_assoc]
    exact Nat.add_le_add_right
      ((Nat.add_le_add_left (Nat.mul_le_mul_left d (declining (Nat.le_succ _))) _).trans ih) _

theorem monotone : Monotone balance := by
  intro x y h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact (Nat.le_add_right _ _).trans (accumulate x d)

set_option maxRecDepth 12000 in
theorem ceiling : balance 3030 ≤ balance 1 + 245 * 512 := by
  decide +kernel

private theorem tierCost_mul_ge (c0 c1 n : ℕ) (hn : 2 ≤ n) :
    c0 * (n - 1) + c1 ≤ tierCost c0 c1 n * (100 * (n - 1)) := by
  unfold tierCost
  have hd : 0 < 100 * (n - 1) := by omega
  have h1 := Nat.div_add_mod (c0 * (n - 1) + c1 + 100 * (n - 1) - 1) (100 * (n - 1))
  have h2 := Nat.mod_lt (c0 * (n - 1) + c1 + 100 * (n - 1) - 1) hd
  rw [Nat.mul_comm] at h1
  omega

theorem choose_digit {n : ℕ} (hn : 2 ≤ n) :
    ∃ j : ℕ, j ≤ 2 ∧
      1117 * 512 * (n - 1) + 1600 * 2 * 512 * 2 ^ (5 * j) ≤
        1600 * tariff n * 2 ^ (1 + 2 * j) * (n - 1) := by
  have hnot : ¬(n ≤ 1) := by omega
  have hdef : tariff n = min (tierCost 17872 51200 n)
      (min (tierCost 4468 409600 n) (tierCost 1117 3276800 n)) := by
    unfold tariff; simp only [hnot, ↓reduceIte]
  rcases min_choice (tierCost 17872 51200 n)
      (min (tierCost 4468 409600 n) (tierCost 1117 3276800 n)) with h0 | h12
  · refine ⟨0, by decide, ?_⟩
    have h := tierCost_mul_ge 17872 51200 n hn
    rw [hdef, h0]
    have hpow0 : (2 : ℕ) ^ (5 * 0) = 1 := rfl
    have hpow1 : (2 : ℕ) ^ (1 + 2 * 0) = 2 := rfl
    rw [hpow0, hpow1]
    nlinarith only [h]
  · rcases min_choice (tierCost 4468 409600 n) (tierCost 1117 3276800 n) with h1 | h2
    · refine ⟨1, by decide, ?_⟩
      have h := tierCost_mul_ge 4468 409600 n hn
      rw [hdef, h12, h1]
      have hpow0 : (2 : ℕ) ^ (5 * 1) = 32 := rfl
      have hpow1 : (2 : ℕ) ^ (1 + 2 * 1) = 8 := rfl
      rw [hpow0, hpow1]
      nlinarith only [h]
    · refine ⟨2, by decide, ?_⟩
      have h := tierCost_mul_ge 1117 3276800 n hn
      rw [hdef, h12, h2]
      have hpow0 : (2 : ℕ) ^ (5 * 2) = 1024 := rfl
      have hpow1 : (2 : ℕ) ^ (1 + 2 * 2) = 32 := rfl
      rw [hpow0, hpow1]
      nlinarith only [h]

theorem spend (x d : ℕ) (hd : 0 < d) (hx : d ≤ x) :
    ∃ j : ℕ, j ≤ 2 ∧
      1117 * 512 * (d * 2 ^ ((x - d) / 2)) + 1600 * 512 * 2 ^ (5 * j) ≤
        1600 * (d * 2 ^ ((x - d) / 2)) * tariff (x + d) * 2 ^ (1 + 2 * j) := by
  obtain ⟨j, hj, hh⟩ := choose_digit (show 2 ≤ x + d by omega)
  refine ⟨j, hj, ?_⟩
  let M := d * 2 ^ ((x - d) / 2)
  have hw := Nat.mul_le_mul_left (1600 * 512 * 2 ^ (5 * j)) (Fringe.weight x d hd hx)
  have hv := Nat.mul_le_mul_right M hh
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < x + d - 1)
  unfold M at hv
  nlinarith only [hw, hv]

theorem split_fee {e x d : ℕ} (he : 35 ≤ e) (hd : 0 < d) (hx : d ≤ x) :
    ∃ i k : ℕ, 41 ≤ i ∧ i ≤ e + 26 ∧ d + 3 * i + 2 * k ≤ x + 68 + 5 * e ∧
      (d : ℝ) * ((1117 / 1600 : ℝ) * (2 ^ 21 / 2 ^ i)) + 1 / 2 ^ k ≤
        (d : ℝ) * tariff (x + d) / (512 * 2 ^ e) := by
  obtain ⟨j, hj, hh⟩ := spend x d hd hx
  let t := (x - d) / 2
  let k := e + 1 + t - 3 * j
  refine ⟨e + 22 + 2 * j, k, by omega, by omega, by unfold k t; omega, ?_⟩
  have hv : (1117 : ℝ) * 512 * (d * 2 ^ t) + 1600 * 512 * 2 ^ (5 * j) ≤
      1600 * (d * 2 ^ t) * tariff (x + d) * 2 ^ (1 + 2 * j) := by exact_mod_cast hh
  have h₁ : (d : ℝ) * ((1117 / 1600 : ℝ) * (2 ^ 21 / 2 ^ (e + 22 + 2 * j))) =
      1117 * (d * 2 ^ t) / (1600 * 2 ^ e * 2 ^ (1 + 2 * j) * 2 ^ t) := by
    field_simp
    simp only [pow_add]
    ring
  have h₂ : (1 : ℝ) / 2 ^ k =
      1600 * 2 ^ (5 * j) / (1600 * 2 ^ e * 2 ^ (1 + 2 * j) * 2 ^ t) := by
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul]
    have hexp : (2 : ℝ) ^ e * 2 ^ (1 + 2 * j) * 2 ^ t = 2 ^ (5 * j) * 2 ^ k := by
      rw [← pow_add, ← pow_add, ← pow_add, show e + (1 + 2 * j) + t = 5 * j + k by unfold k; omega]
    linarith [mul_comm (1600 : ℝ) ((2 : ℝ) ^ e * 2 ^ (1 + 2 * j) * 2 ^ t),
              congrArg (1600 * ·) hexp]
  rw [h₁, h₂, ← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hm := mul_le_mul_of_nonneg_right hv (by positivity : (0 : ℝ) ≤ 2 ^ e)
  convert hm using 1 <;> ring

end Circuit.FringeWide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
