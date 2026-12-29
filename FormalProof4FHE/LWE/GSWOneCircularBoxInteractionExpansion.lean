import FormalProof4FHE.LWE.GSWOneCircularBoxTangentSecurity

/-! # Recovering local functions from their centered terms on a finite box -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BoxInteraction

/-! ## A centered product expansion on a finite box -/

section
variable {d q : ℕ} [NeZero q]
local notation "Inputs" => Fin d → Fin q
local notation "SetN" => Finset (Fin d)
local notation "Fun" => (Fin d → Fin q) → ℝ
local notation "whole" => (Finset.univ : Finset (Fin d))

/-- The centered indicator of the desired digit, scaled by the alphabet size. -/
noncomputable def factor (a x : Fin q) : ℝ := (if x = a then (q:ℝ) else 0) - (1:ℝ)

theorem bound_factor (a x : Fin q) : |factor a x| ≤ (q:ℝ) := by
  have h : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  unfold factor
  split <;> rw [abs_le] <;> constructor <;> linarith

omit [NeZero q] in
theorem centered (a : Fin q) : (𝔼 x, factor a x) = 0 := by
  rw [Fintype.expect_eq_sum_div_card]
  simp [factor,Finset.sum_sub_distrib]

noncomputable def term (a : Inputs) (F : Fun) (T : SetN) : ℝ :=
  𝔼 x, F x * ∏ i ∈ T, factor (a i) (x i)

omit [NeZero q] in
theorem product (a x : Inputs) :
    ∏ i, (1+factor (a i) (x i)) = if x = a then (q:ℝ)^d else 0 := by
  have he (i : Fin d) : 1+factor (a i) (x i) = if x i = a i then (q:ℝ) else 0 := by
    unfold factor
    ring
  simp only [he,Finset.prod_ite_zero,Finset.mem_univ,forall_const,← funext_iff,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem reconstruct (a : Inputs) (F : Fun) :
    ∑ T ∈ (whole).powerset, term a F T = F a := by
  unfold term
  rw [← Finset.expect_sum_comm]
  simp only [← Finset.mul_sum,← Finset.prod_one_add,product]
  rw [Fintype.expect_eq_sum_div_card]
  simp [mul_ite]

theorem term_le (a : Inputs) (F : Fun) (T : SetN) :
    |term a F T| ≤ (q:ℝ)^T.card * 𝔼 x, |F x| := by
  refine (Finset.abs_expect_le _ _).trans ?_
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  rw [abs_mul,mul_comm,Finset.abs_prod]
  exact mul_le_mul_of_nonneg_right
    (by
      simpa using Finset.prod_le_prod₀ (s := T) (fun _ _ ↦ abs_nonneg _)
        (fun i _ ↦ bound_factor (a i) (x i)))
    (abs_nonneg _)

end

/-! ## A sum of arbitrary functions of small sets has no higher interaction -/

section
variable {d q : ℕ} [NeZero q]
local notation "Inputs" => Fin d → Fin q
local notation "SetN" => Finset (Fin d)
local notation "Fun" => (Fin d → Fin q) → ℝ

def Depends (S : SetN) (F : Fun) := ∀ x y, (∀ i ∈ S, x i = y i) → F x = F y

theorem vanish {S T : SetN} {F : Fun} (a : Inputs) (hf : Depends S F)
    {i : Fin d} (hi : i ∈ T) (hs : i ∉ S) : term a F T = 0 := by
  let G : Fun := fun x ↦ F x * ∏ j ∈ T.erase i, factor (a j) (x j)
  have hg (x : Inputs) (u : Fin q) : G (x + Pi.single i u) = G x := by
    have he (j : Fin d) (h : j ≠ i) : (x + Pi.single i u : Inputs) j = x j := by simp [h]
    refine congrArg₂ (· * ·) (hf _ _ (fun j hj ↦ he j (by rintro rfl; contradiction))) ?_
    exact Finset.prod_congr rfl fun j hj ↦ congrArg (factor (a j)) (he j (Finset.mem_erase.mp hj).1)
  have ht (u : Fin q) : (𝔼 x : Inputs, G x * factor (a i) (x i + u)) = term a F T := by
    refine Fintype.expect_equiv (Equiv.addRight (Pi.single i u)) _ _ fun x ↦ ?_
    rw [← hg x u]
    simp only [G,Equiv.coe_addRight,← Finset.prod_erase_mul _ _ hi,mul_assoc,Pi.add_apply,Pi.single_eq_same]
  rw [← Finset.expect_const (ι := Fin q) Finset.univ_nonempty (term a F T)]
  rw [← Finset.expect_congr (s := Finset.univ) rfl (fun u _ ↦ ht u),Finset.expect_comm]
  have hx (x : Inputs) : (𝔼 u : Fin q, factor (a i) (x i + u)) = 0 := by
    refine Eq.trans ?_ (centered (a i))
    exact Fintype.expect_equiv (Equiv.addLeft (x i)) _ _ (fun _ ↦ rfl)
  simp only [← Finset.mul_expect,hx,mul_zero,Finset.expect_const Finset.univ_nonempty]

def Local (r : ℕ) (F : Fun) :=
  ∃ (I : Type) (_ : Fintype I) (f : I → Fun),
    (∀ i, ∃ S : SetN, S.card ≤ r ∧ Depends S (f i)) ∧ ∀ x, F x = ∑ i, f i x

theorem low {r : ℕ} {F : Fun} (hf : Local r F) (a : Inputs) (T : SetN) (ht : r < T.card) :
    term a F T = 0 := by
  obtain ⟨I,_,g,hg,he⟩ := hf
  simp only [term,he,Finset.sum_mul,Finset.expect_sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  obtain ⟨S,hs,hf⟩ := hg j
  have hn : ¬ T ⊆ S := fun h ↦ (Finset.card_le_card h).not_gt (hs.trans_lt ht)
  obtain ⟨i,hi,hu⟩ := Finset.not_subset.mp hn
  exact vanish a hf hi hu

end

/-! ## Bounding a prescribed point by the absolute average -/

section
variable {d q : ℕ} [NeZero q]
local notation "Inputs" => Fin d → Fin q
local notation "Fun" => (Fin d → Fin q) → ℝ
local notation "whole" => (Finset.univ : Finset (Fin d))

def price (d q r : ℕ) := ∑ T ∈ (Finset.univ : Finset (Fin d)).powerset,
  if T.card ≤ r then q^T.card else 0

theorem mass (d r : ℕ) : price d q r * q^d ≤ q^(2*r)*(q+1)^d := by
  have h : (q+1)^d = ∑ T ∈ (Finset.univ : Finset (Fin d)).powerset, q^(d-T.card) := by
    have h := Finset.prod_add (fun _ : Fin d ↦ (1:ℕ)) (fun _ ↦ q) Finset.univ
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_pow,one_mul,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),add_comm 1] using h
  rw [price,Finset.sum_mul,h,Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ ↦ ?_
  split
  · rw [← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (NeZero.pos _)
    omega
  simp

noncomputable def lower (r : ℕ) (a : Inputs) (F : Fun) :=
  ∑ T ∈ (whole).powerset, if T.card ≤ r then term a F T else 0

theorem estimate (r : ℕ) (a : Inputs) (F : Fun) :
    |lower r a F| ≤ (price d q r:ℝ) * 𝔼 x, |F x| := by
  have hm : (∑ T ∈ (whole).powerset, if T.card ≤ r then (q:ℝ)^T.card else 0) ≤
      (price d q r:ℝ) := by simp [price]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun T _ ↦ ?_
  split
  · exact term_le a F T
  simp

theorem recover {r : ℕ} (a : Inputs) {F : Fun} (hf : Local r F) : lower r a F = F a := by
  refine Eq.trans ?_ (reconstruct a F)
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  split
  · rfl
  next h => exact (low hf a T (Nat.lt_of_not_ge h)).symm

theorem pin {r : ℕ} (a : Inputs) {F : Fun} (hf : Local r F) :
    |F a| ≤ (price d q r:ℝ) * 𝔼 x, |F x| := by
  rw [← recover a hf]
  exact estimate _ _ _

end

end FormalProof4FHE.LWE.GSWOneCircular.BoxInteraction
