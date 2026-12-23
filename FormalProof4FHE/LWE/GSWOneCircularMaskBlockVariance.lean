import FormalProof4FHE.LWE.GSWOneCircularMaskBlock

/-! # An n-bit second moment even when the challenge hides only d bits -/

open Matrix OracleComp
open scoped FormalProof4FHE BigOperators ENNReal RealInnerProductSpace
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Block
open Restriction Prediction GSWSelfKey GSWSampling Tangent.Clique

variable {q d n : ℕ} [NeZero q] (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
  (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Mat" => Masks q n M
local notation "V" => (Fin M → ZMod q)
local notation "I" => (Bits n × V)
local notation "W" => EuclideanSpace ℝ I
local notation "Z" => (fun s : Bits n ↦ Direct.signal g p s ∅)
local notation "B" => exterior e g p

noncomputable def change : (V → ℝ) →ₗ[ℝ] W where
  toFun f := WithLp.toLp 2 (fun i : I ↦ f (i.2 + Z i.1) - f (i.2 + B i.1))
  map_add' f h := by ext; simp [PiLp.add_apply]; ring
  map_smul' c f := by ext; simp [PiLp.smul_apply, mul_sub]

noncomputable def values (A : Mat) := change e g p (smooth g p χ D A)
noncomputable def space := Submodule.span ℝ (Set.range (values e g p χ D))

local notation "U" => space e g p χ D

noncomputable def row (A : Mat) : U :=
  ⟨values e g p χ D A, Submodule.subset_span (Set.mem_range_self A)⟩

local notation "R" => row e g p χ D
local notation "J" => Shear.sample (n := n) g p

theorem identity :
    Direct.curve g p χ D ∅ - 2 * gap e g p χ D = 𝔼 A, J A (R A).val := by
  rw [Mask.signed, gap_eq, ← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  rw [offsetMean, offsetMean, ← Finset.expect_sub_distrib]
  change _ = 𝔼 s, (smooth g p χ D A (vecMul (binaryEmbed s) A + Z s) -
    smooth g p χ D A (vecMul (binaryEmbed s) A + B s))
  simp only [contrast, sub_sub_sub_cancel_right]

theorem preimage (x : U) : ∃ f, change e g p f = x.val := by
  have hs : U ≤ LinearMap.range (change e g p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨A,rfl⟩
    exact ⟨_,rfl⟩
  exact hs x.property

noncomputable def read (x : U) (s : Bits n) (A : Mat) :=
  x.val (s, vecMul (binaryEmbed s) A)

theorem shift (x : U) (s t : Bits n) (i : Fin n) (hs : s i = true) (ht : t i = false) :
    (𝔼 A : Mat, read e g p χ D x s A * read e g p χ D x t A) = 0 := by
  let H : Mat := fun j ↦ if j = i then inside e g p s else 0
  have hu : vecMul (binaryEmbed s) H = inside e g p s := by
    funext j
    simp [vecMul, dotProduct, H, ite_apply, mul_ite, binaryEmbed, hs]
  have hv : vecMul (binaryEmbed t) H = 0 := by
    funext j
    simp [vecMul, dotProduct, H, ite_apply, mul_ite, binaryEmbed, ht]
  obtain ⟨f,hf⟩ := preimage e g p χ D x
  have hr (A : Mat) : read e g p χ D x s A =
      f (vecMul (binaryEmbed s) A + Z s) - f (vecMul (binaryEmbed s) A + B s) := by
    rw [read, ← hf]; rfl
  simp only [hr, sub_mul, Finset.expect_sub_distrib]
  apply sub_eq_zero.mpr
  refine Fintype.expect_equiv (Equiv.addRight H) _ _ fun A ↦ ?_
  simp only [Equiv.coe_addRight, read, vecMul_add, hu, hv, add_zero]
  rw [add_assoc, exterior, add_sub_cancel]

theorem distinct (x : U) (s t : Bits n) (hne : s ≠ t) :
    (𝔼 A : Mat, read e g p χ D x s A * read e g p χ D x t A) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  cases hs : s i <;> cases ht : t i <;> simp [hs,ht] at hi
  · simp_rw [mul_comm (read e g p χ D x s _)]
    exact shift e g p χ D x t s i ht hs
  exact shift e g p χ D x s t i hs ht

theorem diag (x : U) (s : Bits n) :
    (𝔼 A : Mat, (read e g p χ D x s A)^2) = 𝔼 v : V, (x.val (s,v))^2 := by
  by_cases h : s = fun _ ↦ false
  · subst s
    obtain ⟨f,hf⟩ := preimage e g p χ D x
    simp [read, ← hf, change, exterior, inside_zero]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have ht : s i = true := by simpa using hi
  simpa only [read, add_zero] using Mask.uniform s i ht (fun v : V ↦ x.val (s,v)^2) 0

theorem second (x : U) :
    (𝔼 A : Mat, (J A x.val)^2) =
      (‖x‖^2 / (Fintype.card I : ℝ)) / (2:ℝ)^n := by
  let f := read e g p χ D x
  have he : ‖x‖^2 / (Fintype.card I : ℝ) = 𝔼 s, 𝔼 v, (x.val (s,v))^2 := by
    change ‖x.val‖^2 / _ = _
    rw [← Finset.expect_product (f := fun i : I ↦ x.val i ^ 2), Finset.univ_product_univ,
      Fintype.expect_eq_sum_div_card, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [he]
  change (𝔼 A, (𝔼 s, f s A)^2) = _
  have hd (s : Bits n) : (𝔼 A, 𝔼 t, f t A * f s A) =
      (𝔼 v, (x.val (s,v))^2) / (2:ℝ)^n := by
    rw [Finset.expect_comm, Fintype.expect_eq_sum_div_card, Finset.sum_eq_single s]
    · rw [← diag e g p χ D x s]
      simp [Bits, sq, f]
    · exact fun t _ h ↦ distinct e g p χ D x t s h
    · simp
  conv_lhs => simp only [sq, Finset.expect_mul, Finset.mul_expect]
  rw [Finset.expect_comm]
  simp_rw [hd]
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
  ring

noncomputable def rank := Module.finrank ℝ U
noncomputable def variance := (𝔼 A, ‖R A‖^2) / (Fintype.card I : ℝ)

theorem weighted :
    (Direct.curve g p χ D ∅ - 2 * gap e g p χ D)^2 ≤
      (rank e g p χ D : ℝ) * variance e g p χ D / 2^n := by
  let b := stdOrthonormalBasis ℝ (space e g p χ D)
  let c := fun i A ↦ ⟪b i, R A⟫
  let t := fun i A ↦ J A (b i).val
  let a := fun i ↦ 𝔼 A, c i A * t i A
  have he : Direct.curve g p χ D ∅ - 2 * gap e g p χ D = ∑ i, a i := by
    rw [identity]
    unfold a
    rw [← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun A _ ↦ ?_
    let f := (J A).comp (space e g p χ D).subtype
    change f (R A) = _
    conv_lhs => rw [← b.sum_repr' (R A), map_sum]
    simp only [map_smul, smul_eq_mul]
    rfl
  have hu (i) : (a i)^2 ≤ (𝔼 A, (c i A)^2) / (Fintype.card I : ℝ) / 2^n := by
    refine (Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (c i) (t i)).trans_eq ?_
    unfold t
    rw [second, b.orthonormal.norm_eq_one, one_pow]
    ring
  rw [he]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1:ℝ)) a
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_fin, mul_one] at hs
  refine hs.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hu i)
    (by positivity)).trans_eq ?_)
  rw [← Finset.sum_div, ← Finset.sum_div, ← Finset.expect_sum_comm]
  simp only [c, b.sum_sq_inner_right, rank, variance, mul_div_assoc]

theorem variance_le : variance e g p χ D ≤ 1 := by
  have hb (A : Mat) (y : V) : smooth g p χ D A y ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    change _ ≤ (1:ℝ≥0∞).toReal
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  rw [variance, div_le_iff₀ (by positivity), one_mul]
  refine Finset.expect_le Finset.univ_nonempty fun A _ ↦ ?_
  change ‖(R A).val‖^2 ≤ _
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum (g := fun _ ↦ (1:ℝ)) fun i _ ↦ ?_).trans_eq (by simp)
  rw [Real.norm_eq_abs, sq_abs]
  change (smooth g p χ D A (i.2 + Z i.1) - smooth g p χ D A (i.2 + B i.1))^2 ≤ 1
  have hx := hb A (i.2 + Z i.1)
  have hy := hb A (i.2 + B i.1)
  nlinarith [hx.1,hx.2,hy.1,hy.2]

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Block
