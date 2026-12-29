import FormalProof4FHE.LWE.GSWOneCircularExtraSampleSecurity

/-! # A labelled collision estimate for finite tests -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LabelledHash

/-! ## Centred indicators with a disclosed label -/

section

variable {Y I R C : Type} [Fintype Y] [Nonempty Y] [Fintype I]
  [Fintype C]
variable (h : R → I → Y) (f : I → C) (D : R → C → Y → ℝ)

noncomputable def kernel (x y : Y) : ℝ :=
  (if x = y then (Fintype.card Y : ℝ) else 0) - 1

theorem test (x : Y) (g : Y → ℝ) :
    (𝔼 y, kernel x y * g y) = g x - 𝔼 y, g y := by
  have hn : 0 < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [kernel,sub_mul,one_mul,Finset.expect_sub_distrib,ite_mul,zero_mul]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  field_simp

theorem mean (x : Y) : (𝔼 y, kernel x y) = 0 := by
  simpa only [mul_one,Finset.expect_const Finset.univ_nonempty,sub_self] using
    test x (fun _ ↦ 1)

theorem product (x y : Y) : (𝔼 z, kernel x z * kernel y z) = kernel y x := by
  rw [test,mean,sub_zero]

noncomputable def cell (a : R) (l : C) (y : Y) : ℝ :=
  𝔼 i, if f i = l then kernel (h a i) y else 0

theorem read (a : R) :
    (𝔼 y, ∑ l, cell h f a l y * D a l y) =
      (𝔼 i, D a (f i) (h a i)) - 𝔼 i, 𝔼 y, D a (f i) y := by
  simp only [cell,Finset.expect_mul,ite_mul,zero_mul,← Finset.expect_sum_comm,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Finset.expect_comm]
  simp only [test,Finset.expect_sub_distrib]

theorem energy (a : R) :
    (𝔼 y, ∑ l, cell h f a l y ^ 2) =
      𝔼 i, 𝔼 j, if f i = f j then kernel (h a i) (h a j) else 0 := by
  simp only [cell,sq,Finset.expect_mul,Finset.mul_expect,ite_mul,zero_mul,
    ← Finset.expect_sum_comm, Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_ite,mul_zero]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun i _ ↦ ?_
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun j _ ↦ ?_
  by_cases e : f i = f j
  · simp only [e,ite_true,product]
  simp only [e,Ne.symm e,ite_false,Finset.expect_const Finset.univ_nonempty]

end

/-! ## Statistical distance for tests of a seed, a label and a hash -/

section

variable {Y I R C : Type} [Fintype Y] [Nonempty Y] [Fintype I]
  [Fintype R] [Nonempty R] [Fintype C]
variable (h : R → I → Y) (f : I → C) (D : R → C → Y → ℝ)

variable {e : I → I → ℝ}

theorem energy_le (he : ∀ i j, 0 ≤ e i j)
    (hc : ∀ i j, (𝔼 a, kernel (h a i) (h a j)) ≤ e i j) :
    (𝔼 a, 𝔼 y, ∑ l, cell h f a l y ^ 2) ≤ 𝔼 i, 𝔼 j, e i j := by
  simp only [energy]
  rw [Finset.expect_comm]
  refine Finset.expect_le_expect fun i _ ↦ ?_
  rw [Finset.expect_comm]
  refine Finset.expect_le_expect fun j _ ↦ ?_
  by_cases b : f i = f j
  · simpa only [b,ite_true] using hc i j
  simpa only [b,ite_false,Finset.expect_const Finset.univ_nonempty] using he i j

omit [Nonempty Y] [Fintype R] [Nonempty R] in
theorem single (a : R) (y : Y) (hd : ∀ l, D a l y ∈ Set.Icc (0:ℝ) 1) :
    (∑ l, cell h f a l y * D a l y) ^ 2 ≤
      (Fintype.card C : ℝ) * ∑ l, cell h f a l y ^ 2 := by
  have hb : (∑ l, D a l y ^ 2) ≤ (Fintype.card C : ℝ) := by
    calc
      _ ≤ ∑ _ : C, (1:ℝ) := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        nlinarith [(hd l).1,(hd l).2]
      _ = _ := by simp
  rw [mul_comm]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))

theorem bound (he : ∀ i j, 0 ≤ e i j)
    (hc : ∀ i j, (𝔼 a, kernel (h a i) (h a j)) ≤ e i j)
    (hd : ∀ a l y, D a l y ∈ Set.Icc (0:ℝ) 1) :
    |(𝔼 a, 𝔼 i, D a (f i) (h a i)) - 𝔼 a, 𝔼 i, 𝔼 y, D a (f i) y| ≤
      Real.sqrt ((Fintype.card C : ℝ) * 𝔼 i, 𝔼 j, e i j) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,← Finset.expect_sub_distrib]
  simp only [← read h f D]
  refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (energy_le h f he hc)
    (Nat.cast_nonneg (Fintype.card C)))
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun a _ ↦ ?_
  refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
  rw [Finset.mul_expect]
  exact Finset.expect_le_expect fun y _ ↦ single h f D a y (fun l ↦ hd a l y)

end

end FormalProof4FHE.LWE.GSWOneCircular.LabelledHash
