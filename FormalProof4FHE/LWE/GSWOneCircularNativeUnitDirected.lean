import FormalProof4FHE.LWE.GSWOneCircularPrediction

/-! # A bound for a uniformly chosen increment in a finite additive group -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeUnit
open GSWSelfKey Prediction

variable {X I : Type} [Fintype I] [Nonempty I] [AddCommGroup X]
  (v : I → X) (f : X → ℝ)

noncomputable def step (x : X) := 𝔼 j, f (x + v j)

noncomputable def energy (x : X) := 𝔼 j, (f (x + v j) - f x)^2

theorem step_square (x : X) :
    step v (fun y ↦ (f y)^2) x =
      (f x)^2 + 2*f x*(step v f x - f x) + energy v f x := by
  have he (j) : f (x+v j)^2 = (f x)^2 + 2*f x*(f (x+v j)-f x) +
      (f (x+v j)-f x)^2 := by ring
  simp only [step,energy,he,Finset.expect_add_distrib,← Finset.mul_expect,
    Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]

theorem lower {δ : ℝ} (x : X) (hf : |f x| ≤ 1) (hd : |step v f x - f x| ≤ δ) :
    (f x)^2 + energy v f x ≤ step v (fun y ↦ (f y)^2) x + 2*δ := by
  have hh := (abs_le.mp ((abs_mul (f x) (step v f x - f x)).le.trans
    ((mul_le_mul hf hd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)))).1
  rw [step_square]
  linarith

theorem one_term (i : I) (x : X) :
    (f (x+v i)-f x)^2 ≤ (Fintype.card I:ℝ) * energy v f x := by
  rw [energy,Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _ (by positivity)]
  exact Finset.single_le_sum (f := fun j ↦ (f (x+v j)-f x)^2)
    (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)

omit [Nonempty I] in
theorem diff_step {δ : ℝ} (h : ∀ x, |step v f x - f x| ≤ δ) (a x : X) :
    |step v (fun y ↦ f (y+a) - f y) x - (f (x+a) - f x)| ≤ δ + δ := by
  have he : step v (fun y ↦ f (y+a) - f y) x - (f (x+a) - f x) =
      (step v f (x+a) - f (x+a)) - (step v f x - f x) := by
    simp only [step,add_right_comm x _ a,Finset.expect_sub_distrib]
    ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add (h _) (h _))

/-- The increments need not be involutions or generate a subgroup of
small order. The bound is independent of the order of every increment. -/
theorem directed [Fintype X] {δ : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h : ∀ x, |step v f x - f x| ≤ δ) (i : I) (y : X) :
    (f (y + v i) - f y)^4 ≤ 20 * (Fintype.card I:ℝ) * δ := by
  let g := fun x ↦ f (x+v i) - f x
  let b := (g y)^2/2
  have hb : 0 ≤ b := by unfold b; positivity
  have h1 (x : X) : |f x| ≤ 1 := by rw [abs_of_nonneg (hf x).1]; exact (hf x).2
  have h2 (x : X) : |g x| ≤ 1 := by
    unfold g
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (hf _).1).trans (hf _).2,
      (sub_le_self _ (hf _).1).trans (hf _).2⟩
  have sq1 {a : ℝ} (ha : |a| ≤ 1) : a^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hu : b ≤ 1/2 := by
    unfold b
    gcongr
    exact sq1 (h2 y)
  let H := fun x ↦ (g x)^2 + b*(f x)^2
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ H Finset.univ_nonempty
  have hx' : b ≤ (g x)^2 := by
    have hy := hx y (Finset.mem_univ _)
    have he := mul_le_mul_of_nonneg_left (sq1 (h1 x)) hb
    have hp := mul_nonneg hb (sq_nonneg (f y))
    have hb' : (g y)^2 = 2*b := by unfold b; ring
    unfold H at hy
    linarith
  have hh : step v (fun z ↦ g z^2) x + b * step v (fun z ↦ f z^2) x ≤ H x := by
    rw [step,step,Finset.mul_expect,← Finset.expect_add_distrib]
    exact Finset.expect_le Finset.univ_nonempty fun j _ ↦ hx _ (Finset.mem_univ _)
  have hg := lower v g x (h2 x) (diff_step v f h (v i) x)
  have he := mul_le_mul_of_nonneg_left (lower v f x (h1 x) (h x)) hb
  have hp : 0 ≤ energy v g x := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  have hd := (abs_nonneg _).trans (h x)
  have he' : b * energy v f x ≤ 5*δ := by
    unfold H at hh
    linarith [mul_le_mul_of_nonneg_right hu hd]
  have hq : b*b ≤ (Fintype.card I:ℝ) * (5*δ) := calc
    _ ≤ b*(g x)^2 := mul_le_mul_of_nonneg_left hx' hb
    _ ≤ b*((Fintype.card I:ℝ)*energy v f x) :=
      mul_le_mul_of_nonneg_left (one_term v f i x) hb
    _ = (Fintype.card I:ℝ)*(b*energy v f x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg _)
  change (g y)^4 ≤ _
  unfold b at hq
  linarith

section

variable {n d : ℕ} [NeZero d] [NeZero n]
local notation "V" => Fin n → ZMod d
local notation "U" => Finset (Fin n)

def unitAt (i : Fin n) : V := Pi.single i 1

def sumAt (A : U) : V := fun i ↦ if i ∈ A then 1 else 0

omit [NeZero d] [NeZero n] in
theorem sum_insert (A : U) (i : Fin n) (hi : i ∉ A) :
    (sumAt (d := d) (insert i A)) = sumAt A + unitAt i := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [sumAt,hi,unitAt]
  simp [sumAt,hj,unitAt]

omit [NeZero d] [NeZero n] in
theorem path (F : (V) → ℝ) {b : ℝ} (h : ∀ x i, |F (x+unitAt i) - F x| ≤ b) (A : U) :
    |F (sumAt A) - F 0| ≤ A.card * b := by
  induction A using Finset.induction_on with
  | empty =>
    have hz : (sumAt ∅ : V) = 0 := by funext j; simp [sumAt]
    simp [hz]
  | @insert i A hi ih =>
    rw [sum_insert _ _ hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm _ b]
    exact (abs_sub_le _ _ _).trans (add_le_add (h _ i) ih)

omit [NeZero d] in
theorem binary_path (F : (V) → ℝ) {b : ℝ} (h : ∀ x i, |F (x+unitAt i) - F x| ≤ b) :
    |(𝔼 w : Bits n, F (binaryEmbed w)) - F 0| ≤ n*b := by
  have hb := (abs_nonneg _).trans (h 0 0)
  rw [← Finset.expect_const (ι := Bits n) Finset.univ_nonempty (F 0),
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun w _ ↦ ?_)
  let A := Finset.univ.filter fun i ↦ w i = true
  have he : (binaryEmbed w : V) = sumAt A := by
    funext j
    simp [A,binaryEmbed,sumAt]
  have ha : A.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ A
  rw [he]
  exact (path F h A).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hb)

/-- A single hidden positive increment controls the mean after adding
an independent fair bit in each coordinate, with polynomial loss. -/
theorem mean_bound (F : (V) → ℝ) (hf : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    {δ : ℝ} (h : ∀ x, |step unitAt F x - F x| ≤ δ) :
    |(𝔼 w : Bits n, F (binaryEmbed w)) - F 0|^4 ≤ 20 * (n:ℝ)^5 * δ := by
  let G := fun p : (V) × Fin n ↦ |F (p.1 + unitAt p.2) - F p.1|
  obtain ⟨⟨x,i⟩,_,hx⟩ := Finset.exists_max_image Finset.univ G Finset.univ_nonempty
  have hu := binary_path F (b := G (x,i)) fun z j ↦ hx (z,j) (Finset.mem_univ _)
  refine (pow_le_pow_left₀ (abs_nonneg _) hu 4).trans ?_
  have hh := directed unitAt F hf h i x
  rw [Fintype.card_fin] at hh
  rw [mul_pow]
  have hg : (G (x,i))^4 = (F (x+unitAt i) - F x)^4 := by
    exact Even.pow_abs (by decide : Even 4) _
  rw [hg]
  refine (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ (n:ℝ)^4)).trans_eq ?_
  ring

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeUnit
