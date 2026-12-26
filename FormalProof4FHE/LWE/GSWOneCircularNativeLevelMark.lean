import FormalProof4FHE.LWE.GSWOneCircularNativeRowsSecurity

/-! # Random sets of fair coordinates -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeLevel
open Prediction
open NativeMoment (ones ones_le level_card central_bound)

section

variable {I : Type} [Fintype I]
local notation "L" => I → Bool
local notation "Weights" => I → Bool → ℝ

def law (p : Weights) (x : L) := ∏ i, p i (x i)

def Normal (p : Weights) := (∀ i j, 0 ≤ p i j) ∧ ∀ i, p i true + p i false = 1

theorem total {p : Weights} (h : Normal p) : ∑ x, law p x = 1 := by
  unfold law
  rw [← Fintype.prod_sum]
  simp only [Fintype.sum_bool,h.2,Finset.prod_const_one]

theorem law_nonneg {p : Weights} (h : Normal p) (x : L) : 0 ≤ law p x :=
  Finset.prod_nonneg fun _ _ ↦ h.1 _ _

def mark (t : I → ℝ) (i : I) (b : Bool) := if b then t i else 1-t i

omit [Fintype I] in
theorem mark_normal {t : I → ℝ} (h : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) :
    Normal (mark t) := by
  refine ⟨fun i b ↦ ?_,fun i ↦ by simp [mark]⟩
  cases b
  · exact sub_nonneg.mpr (h i).2
  · exact (h i).1

noncomputable def toggle (i : I) : Equiv.Perm (I → Bool) :=
  Function.Involutive.toPerm (fun x j ↦ if j = i then !x j else x j)
    (by intro x; funext j; by_cases hj : j = i <;> simp [hj])

omit [Fintype I] in
theorem toggle_apply (i : I) (x : L) (j : I) :
    toggle i x j = if j = i then !x j else x j := rfl

theorem shift_ones (x : L) (i : I) (hi : x i = false) :
    ones (toggle i x) = ones x + 1 := by
  unfold ones
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j ↦ if x j then 1 else 0) (Finset.mem_univ i)]
  simp only [toggle_apply,hi,ite_true,Bool.not_false,Bool.false_eq_true,
    ite_false,zero_add]
  rw [add_comm]
  apply congrArg (· + 1)
  exact Finset.sum_congr rfl fun j hj ↦ by simp only [ite_eq_right (Finset.mem_erase.mp hj).1]

theorem shift_law (x : L) (t : I → ℝ) (i : I) (hi : x i = false) :
    t i * law (mark t) x = (1-t i) * law (mark t) (toggle i x) := by
  unfold law
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j ↦ mark t j (toggle i x j)) (Finset.mem_univ i)]
  have he : (∏ j ∈ Finset.univ.erase i, mark t j (toggle i x j)) =
      ∏ j ∈ Finset.univ.erase i, mark t j (x j) := by
    apply Finset.prod_congr rfl
    exact fun j hj ↦ by simp [toggle_apply,(Finset.mem_erase.mp hj).1]
  rw [he,mul_left_comm]
  simp [mark,toggle_apply,hi]

noncomputable def share (t : I → ℝ) (i : I) (x : L) : ℝ :=
  if x i then law (mark t) x / (ones x : ℝ) else 0

theorem split_share (t : I → ℝ) (h : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (i : I) (x : L) :
    t i * (law (mark t) x / ((ones x:ℝ) + 1)) ≤
      t i * share t i x + (1-t i) * share t i (toggle i x) := by
  cases hi : x i
  · simp only [share,toggle_apply,hi,ite_true,Bool.not_false,Bool.false_eq_true,
      ite_false,mul_zero,zero_add,shift_ones x i hi,Nat.cast_add,Nat.cast_one]
    rw [← mul_div_assoc,← mul_div_assoc,shift_law x t i hi]
  · have hx : 0 < ones x := by
      unfold ones
      exact lt_of_lt_of_le (by simp [hi] : 0 < (if x i then 1 else 0 : ℕ))
        (Finset.single_le_sum (f := fun j ↦ if x j then 1 else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    simp [share,toggle_apply,hi]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (law_nonneg (mark_normal h) x) (by positivity)
        (by linarith)) (h i).1

theorem sum_share (t : I → ℝ) (h : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (x : L) :
    ∑ i, share t i x ≤ law (mark t) x := by
  have he : ∑ i, share t i x =
      (ones x:ℝ) * (law (mark t) x / (ones x:ℝ)) := by
    rw [ones,Nat.cast_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by cases hi : x i <;> simp [share,hi,ones]
  rw [he]
  by_cases hc : ones x = 0
  · simpa [hc] using law_nonneg (mark_normal h) x
  rw [mul_div_cancel₀ _ (by exact_mod_cast hc : (ones x:ℝ) ≠ 0)]

theorem inverse_mean (t : I → ℝ) (h : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) :
    (∑ i, t i) * (∑ x, law (mark t) x / ((ones x:ℝ) + 1)) ≤ 1 := by
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ i, ∑ x, share t i x := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun x _ ↦ split_share t h i x).trans ?_
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
        Equiv.sum_comp (toggle i) (share t i)]
      linarith
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact (Finset.sum_le_sum fun x _ ↦ sum_share t h x).trans_eq (total (mark_normal h))

end

/-! ## A bound for a fixed set of unbiased positions -/

section

variable {I : Type} [Fintype I]
local notation "L" => I → Bool
local notation "sz" => Fintype.card I

theorem size_bound (n c : ℕ) : (n+1)*(n.choose c)^2 ≤ 4*(2^n)^2 := by
  let r := (n+1)/2
  have hu : n ≤ 2*r := by unfold r; omega
  have hc := (Nat.choose_le_choose c hu).trans (Nat.choose_le_centralBinom c r)
  refine (Nat.mul_le_mul (Nat.add_le_add_right hu 1) (Nat.pow_le_pow_left hc 2)).trans
    ((central_bound r).trans ?_)
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul 2 2 r,← mul_pow,← pow_succ']
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 2*r ≤ n+1 by unfold r; omega)) 2

noncomputable def hit (c : ℕ) (x : L) : ℝ := if ones x = c then 1 else 0

theorem fair_bound (c : ℕ) :
    (𝔼 x : L, hit c x)^2 ≤ 4/((sz:ℝ)+1) := by
  have hn := (Nat.mul_le_mul_left (sz+1)
    (Nat.pow_le_pow_left (level_card (I := I) c) 2)).trans (size_bound sz c)
  unfold hit
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_boole,Fintype.card_fun,Fintype.card_bool,
    div_pow,div_le_div_iff₀ (by positivity) (by positivity),mul_comm]
  exact_mod_cast hn

def paint (d w x : L) : L := fun i ↦ if w i then x i else d i

abbrev Free (w : L) := {i : I // w i = true}
abbrev Fixed (w : L) := {i : I // ¬w i = true}

def assembly (w : L) : ((Free w → Bool) × (Fixed w → Bool)) ≃ (I → Bool) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
    ((Equiv.sumCompl (fun i ↦ w i = true)).arrowCongr (Equiv.refl Bool))

theorem painted_ones (d w x : L) :
    ones (paint d w x) = ones (fun i : Free w ↦ x i) + ones (fun i : Fixed w ↦ d i) := by
  unfold ones
  rw [← Equiv.sum_comp (Equiv.sumCompl (fun i ↦ w i = true)),Fintype.sum_sum_type]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _
    change (if paint d w x i.val then 1 else 0) = _
    simp [paint,i.property]
  apply Finset.sum_congr rfl
  intro i _
  change (if paint d w x i.val then 1 else 0) = _
  simp [paint,i.property]

theorem free_size (w : L) : Fintype.card (Free w) = ones w := by
  simp [Free,Fintype.card_subtype,ones,Finset.sum_boole]

noncomputable def fraction (d w : L) (c : ℕ) : ℝ := 𝔼 x : L, hit c (paint d w x)

theorem fraction_bound (d w : L) (c : ℕ) :
    fraction d w c ^ 2 ≤ 4/((ones w:ℝ)+1) := by
  let _ : DecidableEq (Free w) := fun i j ↦ Classical.propDecidable (i = j)
  let g := c - ones (fun i : Fixed w ↦ d i)
  have he (x : L) : hit c (paint d w x) ≤ hit g (fun i : Free w ↦ x i) := by
    simp only [hit,painted_ones]
    split
    · next e => rw [ite_eq_left (by unfold g; omega)]
    · split <;> norm_num
  have ha : (𝔼 x : L, hit g (fun i : Free w ↦ x i)) =
      𝔼 x : Free w → Bool, hit g x := by
    have hh := Fintype.expect_equiv (assembly w) (fun p ↦ hit g p.1)
      (fun x ↦ hit g (fun i : Free w ↦ x i)) (by
        intro p
        congr 1
        funext i
        have ht : (Equiv.sumCompl (fun j ↦ w j = true)) (.inl i) = i.val := rfl
        change p.1 i = assembly w p i.val
        rw [← ht]
        simp [assembly]
        rfl)
    rw [← Finset.univ_product_univ,Finset.expect_product] at hh
    simpa only [Finset.expect_const Finset.univ_nonempty] using hh.symm
  have hl := (Finset.expect_le_expect (s := Finset.univ) (fun x _ ↦ he x)).trans_eq ha
  have hb := fair_bound (I := Free w) g
  rw [free_size] at hb
  exact (pow_le_pow_left₀ (Finset.expect_nonneg (fun _ _ ↦ by unfold hit; split <;> norm_num))
    hl 2).trans hb

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeLevel
