import FormalProof4FHE.LWE.GSWOneCircularPhasePackingProducts

/-! # Expanding a product of partially erased phases -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhaseTensor
open PhaseClipping
open scoped ComplexConjugate
open PhasePacking

/-! ## Expanding products of selected phases -/

section
variable {X G I : Type}
local notation "Batch" => X → G → I → ℂ
local notation "Trial" => X × (G → I → ℂ)
local notation "Pick" => G → I
local notation "W" => Finset G
local notation "n" => Fintype.card G

variable [Fintype G] [DecidableEq G]

theorem expand {R : Type} [CommSemiring R] (f g : G → R) :
    (∏ i, (f i+g i)) = ∑ H : W, ∏ i, (if i ∈ H then f i else g i) := by
  have h : (Finset.univ : Finset G).powerset = Finset.univ := by ext; simp
  rw [Finset.prod_add,h]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  rw [Finset.prod_ite]
  congr 1
  · congr 1
    ext
    simp
  · congr 1
    ext
    simp

theorem rows (v : Batch) (z : Trial) (b : ℂ) (a : Pick) :
    row (v z.1) b a = ∑ H : W, row (mixed v z H) b a := by
  have he (H : W) (g : G) :
      mixed v z H g (a g) = if g ∈ H then residue v z g (a g) else z.2 g (a g) := by
    unfold mixed
    split <;> rfl
  simp only [row,he,← Finset.mul_sum]
  rw [← expand (fun g ↦ residue v z g (a g)) (fun g ↦ z.2 g (a g))]
  simp only [residue,sub_add_cancel]

noncomputable def weight (a : ℝ) (H : W) :=
  ∏ g, (if g ∈ H then 2/a else radius)

theorem weight_nonneg {a : ℝ} (ha : 1 ≤ a) (H : W) : 0 ≤ weight a H := by
  apply Finset.prod_nonneg
  intro i _
  split
  · exact div_nonneg (by norm_num) (by linarith)
  · exact radius_pos.le

theorem total (a : ℝ) : (∑ H : W, weight a H) = (2/a + radius)^n := by
  unfold weight
  rw [← expand (fun _ : G ↦ 2/a) (fun _ ↦ radius),Finset.prod_const,Finset.card_univ]

theorem change {a : ℝ} (ha : 1 ≤ a) (H : W) :
    weight 1 H = a^H.card * weight a H := by
  have hp : 0 < a := by linarith
  unfold weight
  have he : a^H.card = ∏ g, (if g ∈ H then a else 1) := by
    rw [Finset.prod_ite_mem,Finset.univ_inter,Finset.prod_const]
  rw [he,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split
  · field_simp
  · simp

variable {x : X → G → I → Fin 4} {v : X → G → I → ℂ} (hv : Select x v)

omit [DecidableEq G] in
include hv in
theorem unit_row (t : X) {f : ℂ} (hf : ‖f‖ ≤ 1) (u : Pick) : ‖row (v t) f u‖ ≤ 1 := by
  unfold row
  rw [norm_mul,norm_prod]
  exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hf).trans
    (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun g _ ↦ PhasePacking.unit hv t g _)

include hv in
theorem uniform {z : Trial} (hz : Small z) {f : ℂ} (hf : ‖f‖ ≤ 1) (u : Pick) (H : W) :
    ‖row (mixed v z H) f u‖ ≤ weight 1 H := by
  unfold row
  rw [norm_mul,norm_prod]
  refine (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hf).trans ?_
  apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
  intro g _
  unfold mixed
  split
  · simpa using two hv hz g (u g)
  · exact hz g _

end

/-! ## Bounding all parts of the expansion -/

section
variable {X G I : Type}
local notation "Weight" => (G → I) → ℂ
local notation "W" => Finset G
local notation "n" => Fintype.card G

variable [Fintype G] [DecidableEq G] [Fintype I]

noncomputable def mass (w : Weight) := 𝔼 u, ‖w u‖

theorem mass_nonneg (w : Weight) : 0 ≤ mass w :=
  Finset.expect_nonneg fun _ _ ↦ norm_nonneg _

noncomputable def totalCost (ng m h : ℕ) (q : ℝ) :=
  4^ng * Real.sqrt (1/(m:ℝ) + q^h)

noncomputable def rate (ng h : ℕ) (a : ℝ) := a^h * (2/a + radius)^ng

theorem rate_nonneg (ng h : ℕ) {a : ℝ} (ha : 1 ≤ a) : 0 ≤ rate ng h a := by
  have h₀ := radius_pos
  have h' : 0 < a := by linarith
  unfold rate
  positivity

variable {x : X → G → I → Fin 4} {v : X → G → I → ℂ} (hv : Select x v)
    {D m : ℕ} {z : Fin m → X × (G → I → ℂ)} (hz : Spaced v D z)
    {f : Fin m → ℂ} (hf : ∀ j, ‖f j‖ ≤ 1)
    {q a : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (hd : 14 ≤ (D:ℝ)*q)
    (ha : 1 ≤ a) (hm : 0 < m)

include hv hz hf hm in
theorem direct (w : Weight) (H : W) :
    ‖𝔼 j, 𝔼 u, w u * row (mixed v (z j) H) (f j) u‖ ≤ mass w * weight 1 H := by
  let _ : NeZero m := ⟨hm.ne'⟩
  refine (norm_average _).trans (Finset.expect_le Finset.univ_nonempty fun j _ ↦ ?_)
  rw [mass, Finset.expect_mul]
  refine (norm_average _).trans (Finset.expect_le_expect fun u _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (uniform hv (hz.1 _) (hf j) u H) (norm_nonneg _)

variable [Nonempty I]

include hv hz hf hq hu hd ha hm in
theorem piece (h : ℕ) {w : Weight} (hw : ∀ u, ‖w u‖ ≤ 1) (H : W) :
    ‖𝔼 j, 𝔼 u, w u * row (mixed v (z j) H) (f j) u‖ ≤
      mass w * a^h * weight a H + 2^n * Real.sqrt (1/(m:ℝ) + q^h) := by
  have hn := mass_nonneg w
  by_cases hl : H.card ≤ h
  · refine (direct hv hz hf hm w H).trans (le_add_of_le_of_nonneg ?_ (by positivity))
    rw [change ha H,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha hl) hn) (weight_nonneg ha H)
  have hp : 0 < a := by linarith
  have hh := weight_nonneg ha H
  refine (decay hv hz hf hm hq hd H w hw).trans (le_add_of_nonneg_of_le (by positivity) ?_)
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (add_le_add le_rfl
      (pow_le_pow_of_le_one hq hu (le_of_not_ge hl)))) (by positivity)

include hv hz hf hq hu hd ha hm in
theorem finite (h : ℕ) {w : Weight} (hw : ∀ u, ‖w u‖ ≤ 1) :
    ‖𝔼 j, 𝔼 u, w u * row (v (z j).1) (f j) u‖ ≤
      mass w * rate n h a + totalCost n m h q := by
  simp only [rows v (z _) _ _,Finset.mul_sum,Finset.expect_sum_comm]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun H _ ↦
    piece hv hz hf hq hu hd ha hm h hw H).trans ?_)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,total,Finset.sum_const,Finset.card_univ,
    Fintype.card_finset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc]
  simp only [rate,totalCost]
  rw [← mul_pow]
  norm_num [mul_assoc]

end

end FormalProof4FHE.LWE.GSWOneCircular.PhaseTensor
