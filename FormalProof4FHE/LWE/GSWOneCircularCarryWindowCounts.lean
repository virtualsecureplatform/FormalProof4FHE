import FormalProof4FHE.LWE.GSWOneCircularCarryWindowContraction

/-! # Second moment bound from the distribution of window differences -/

open scoped BigOperators Classical

namespace FormalProof4FHE.LWE.GSWOneCircular.CarryWindow

open Prediction (Bits)

/-! ## Correlation bound for pairs with many different coordinates -/

section

variable {n g : ℕ}
local notation "W" => Words n g

def radius (g r : ℕ) := length g * (2*r+1)

noncomputable def bias (x y : W) : ℝ := 𝔼 s, kernel g (value x s - value y s)

theorem far {x y : W} {r : ℕ} (hd : radius g r ≤ distance x y) :
    |bias x y| ≤ (1/2:ℝ)^r := by
  have h : (2:ℝ) ^ (2*r+1) ≤ base g ^ distance x y := by
    refine (pow_le_pow_left₀ (by norm_num) (base_power g) (2*r+1)).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (base_ge g) hd
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs,div_pow,div_pow,one_pow,one_pow,le_div_iff₀ (by positivity)]
  have he : (2:ℝ)^(2*r+1) * bias x y ^ 2 ≤ 2 :=
    (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans (raw x y)
  rw [pow_succ,mul_comm 2 r,pow_mul] at he
  linarith

theorem bias_le (x y : W) : bias x y ≤ 1 := by
  exact Finset.expect_le Finset.univ_nonempty fun s _ ↦
    (le_abs_self _).trans (kernel_abs _ _)

end

/-! ## Counting the nearby pairs by recording their differences -/

section

variable {n g : ℕ}
local notation "R" => Digit g
local notation "W" => Words n g
local notation "N" => Fin n

def changed (x y : W) := Finset.univ.filter (fun i ↦ x i ≠ y i)

noncomputable def entry (x y : W) (j : ℕ) : Option (N × R) :=
  if h : j < (changed x y).card then
    let i := (changed x y).orderEmbOfFin rfl ⟨j,h⟩
    some (i,y i)
  else none

theorem read {x y : W} {i : N} {a : R} {j : ℕ} (he : entry x y j = some (i,a)) :
    y i = a := by
  unfold entry at he
  split at he
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
    rfl
  contradiction

theorem written {x y : W} {i : N} {K : ℕ} (h : distance x y ≤ K) (hi : x i ≠ y i) :
    ∃ j : Fin K, entry x y j = some (i,y i) := by
  have hm : i ∈ Set.range ((changed x y).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  obtain ⟨j,rfl⟩ := hm
  exact ⟨⟨j.val,lt_of_lt_of_le j.isLt h⟩,dite_eq_left j.isLt⟩

def volume (n g K : ℕ) := (n * 2^(g+1) + 1)^K

theorem ball (C : Finset W) (x : W) (K : ℕ) :
    (C.filter (fun y ↦ distance x y < K)).card ≤ volume n g K := by
  let code : W → Fin K → Option (N × R) := fun y j ↦ entry x y j
  calc
    _ ≤ (Finset.univ : Finset (Fin K → Option (N × R))).card := by
      refine Finset.card_le_card_of_injOn code (fun _ _ ↦ Finset.mem_univ _) ?_
      intro y hy z hz e
      funext i
      by_cases h : x i ≠ y i
      · obtain ⟨j,hj⟩ := written (Finset.mem_filter.mp hy).2.le h
        exact (read ((congrFun e j).symm.trans hj)).symm
      by_cases h' : x i ≠ z i
      · obtain ⟨j,hj⟩ := written (Finset.mem_filter.mp hz).2.le h'
        exact read ((congrFun e j).trans hj)
      exact (not_not.mp h).symm.trans (not_not.mp h')
    _ = _ := by simp [volume,Digit,ZMod.card]

theorem row_sum (C : Finset W) (x : W) (r : ℕ) :
    ∑ y ∈ C, bias x y ≤ (volume n g (radius g r):ℝ) + C.card * (1/2:ℝ)^r := by
  calc
    _ ≤ ∑ y ∈ C, ((if distance x y < radius g r then (1:ℝ) else 0) + (1/2:ℝ)^r) := by
      refine Finset.sum_le_sum fun y _ ↦ ?_
      split
      · exact (bias_le x y).trans (le_add_of_nonneg_right (by positivity))
      next h =>
        rw [zero_add]
        exact (le_abs_self _).trans (far (le_of_not_gt h))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
        nsmul_eq_mul,mul_one,nsmul_eq_mul]
      exact add_le_add_left (Nat.cast_le.mpr (ball C x _)) _

end

/-! ## Signed counts in each class of the summary -/

section

variable {n g : ℕ}
local notation "R" => Digit g
local notation "W" => Words n g
local notation "S" => Bits n
local notation "H" => half g

theorem dual (a : R) (f : R → ℝ) :
    (∑ t, kernel g (a-t) * f t) = f a - f (a-H) := by
  have he (t : R) : a - t = H ↔ a - H = t := by
    rw [sub_eq_iff_eq_add,sub_eq_iff_eq_add,add_comm]
  simp only [kernel,sub_mul,sub_eq_zero,he,ite_mul,one_mul,zero_mul,
    Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem pair {f : R → ℝ} (hf : Anti f) (a : R) :
    (∑ t, kernel g (a-t) * f t) = 2 * f a := by
  have h := hf (a-H)
  rw [sub_add_cancel] at h
  rw [dual]
  linarith

noncomputable def signed (C : Finset W) (s : S) (t : R) :=
  ∑ x ∈ C, kernel g (value x s - t)

theorem signed_anti (C : Finset W) (s : S) : Anti (signed C s) := by
  intro a
  unfold signed
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← kernel_anti g,sub_add_eq_sub_sub,
    show value x s - a - H = value x s - a + H by
      rw [sub_eq_add_neg (value x s-a),neg_eq_of_add_eq_zero_right (twice g)]]

theorem evaluate (C : Finset W) (s : S) {f : R → ℝ} (hf : Anti f) :
    (∑ t, signed C s t * f t) = 2 * ∑ x ∈ C, f (value x s) := by
  simp only [signed,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ pair hf _

theorem energy_eq (C : Finset W) (s : S) :
    normSq (signed C s) =
      2 * ∑ x ∈ C, ∑ y ∈ C, kernel g (value x s - value y s) := by
  unfold normSq
  simp only [sq]
  rw [evaluate C s (signed_anti C s),Finset.sum_comm]
  rfl

end

/-! ## Second moment of a test within one class -/

section

variable {n g : ℕ}
local notation "R" => Digit g
local notation "W" => Words n g
local notation "S" => Bits n

theorem mean (C : Finset W) (r : ℕ) :
    (𝔼 s, normSq (signed C s)) ≤
      2 * (C.card * ((volume n g (radius g r):ℝ) + C.card * (1/2:ℝ)^r)) := by
  simp only [energy_eq,← Finset.mul_expect,Finset.expect_sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact (Finset.sum_le_sum fun x _ ↦ row_sum C x r).trans_eq (by
    rw [Finset.sum_const,nsmul_eq_mul])

theorem test (C : Finset W) (s : S) {f : R → ℝ} (hf : Anti f) (hu : ∀ a, |f a| ≤ 1) :
    (2 * ∑ x ∈ C, f (value x s))^2 ≤ normSq (signed C s) * 2^(g+1) := by
  rw [← evaluate C s hf]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (nn _))
  calc
    _ ≤ ∑ _t : R, (1:ℝ) := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hu a) 2
    _ = _ := by simp [Digit,ZMod.card]

noncomputable def total (C : Finset W) (f : S → R → ℝ) :=
  𝔼 s, |∑ x ∈ C, f s (value x s)|

theorem total_sq (C : Finset W) (r : ℕ) {f : S → R → ℝ} (hf : ∀ s, Anti (f s))
    (hu : ∀ s a, |f s a| ≤ 1) :
    (total C f)^2 ≤ C.card * (2^g * ((volume n g (radius g r):ℝ) + C.card * (1/2:ℝ)^r)) := by
  refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
  simp only [sq_abs]
  have h := Finset.expect_le_expect (s := Finset.univ)
    (fun s _ ↦ test C s (hf s) (hu s))
  simp only [mul_pow,← Finset.mul_expect,← Finset.expect_mul] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right (mean C r) (by positivity))
  rw [pow_succ (2:ℝ) g] at h'
  linarith

end

end FormalProof4FHE.LWE.GSWOneCircular.CarryWindow
