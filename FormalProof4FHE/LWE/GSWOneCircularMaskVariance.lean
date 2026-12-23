import FormalProof4FHE.LWE.GSWOneCircularMaskChangesFamily

/-! # Exact second moments of the changes under the missing shifts -/

open Matrix OracleComp
open scoped FormalProof4FHE BigOperators ENNReal RealInnerProductSpace
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Shear
open Restriction GSWSelfKey Prediction GSWSampling Tangent.Clique

variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
  (L : Masks q n (errorCount g n p))
local notation "M" => errorCount g n p
local notation "Mat" => Masks q n M
local notation "V" => (Fin M → ZMod q)
local notation "Body" => EuclideanSpace ℝ V
local notation "I" => (Bits n × V)
local notation "W" => EuclideanSpace ℝ I

noncomputable def flatten : (Bits n → V → ℝ) ≃ₗ[ℝ] W where
  toFun f := WithLp.toLp 2 (Function.uncurry f)
  invFun x := fun s y ↦ x (s,y)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def sample (A : Mat) : W →ₗ[ℝ] ℝ where
  toFun x := 𝔼 s : Bits n, x (s, vecMul (binaryEmbed s) A)
  map_add' x y := by simp only [PiLp.add_apply, Finset.expect_add_distrib]
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_expect]

noncomputable def imageSpace :=
  (space g p χ D L).map (flatten g p (n := n)).toLinearMap

local notation "U" => imageSpace g p χ D L

theorem image_rank : Module.finrank ℝ U = rank g p χ D L :=
  (flatten g p (n := n)).finrank_map_eq _

theorem preimage (x : U) :
    ∃ y : Body, flatten g p (changes g p L y) = x.val := by
  obtain ⟨f,hf,he⟩ := x.property
  have hs : space g p χ D L ≤ LinearMap.range (changes g p L) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨A,rfl⟩
    exact ⟨_,rfl⟩
  obtain ⟨y,rfl⟩ := hs hf
  exact ⟨y,he⟩

theorem second (x : U) :
    (𝔼 A : Mat, (sample g p A x.val)^2) =
      (‖x‖^2 / (Fintype.card I : ℝ)) / (2:ℝ)^n := by
  obtain ⟨y,hy⟩ := preimage g p χ D L x
  let z := missing g p L
  have hd (s : Bits n) : (𝔼 A : Mat, (contrast z y s A)^2) =
      𝔼 v : V, (x.val (s,v))^2 := by
    rw [← hy]
    change _ = 𝔼 v : V, (y (v + z s) - y v)^2
    by_cases h : s = fun _ ↦ false
    · subst s
      simp [contrast, z, zero]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have ht : s i = true := by simpa using hi
    simpa only [add_zero, contrast] using
      Mask.uniform s i ht (fun v : V ↦ (y (v + z s) - y v)^2) 0
  have he : ‖x‖^2 / (Fintype.card I : ℝ) = 𝔼 s, 𝔼 v, (x.val (s,v))^2 := by
    change ‖x.val‖^2 / _ = _
    rw [← Finset.expect_product (f := fun i : I ↦ x.val i ^ 2), Finset.univ_product_univ,
      Fintype.expect_eq_sum_div_card, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [he, ← hy]
  change (𝔼 A : Mat, (offsetMean z y A)^2) = _
  rw [energy]
  simp_rw [hd, hy]

noncomputable def row (A : Mat) : U :=
  ⟨flatten g p (changes g p L (centered g p χ D (A-L))),
    _, Submodule.subset_span (Set.mem_range_self (A-L)), rfl⟩

local notation "R" => row g p χ D L
local notation "N" => (Fintype.card I : ℝ)

theorem row_gap :
    (𝔼 A : Mat, sample g p A (R A).val) =
      2 * (Direct.curve g p χ D ∅ - 2 * gap g p χ D L) :=
  identity g p χ D L

variable {ι : Type} [Fintype ι]

noncomputable def power (u : U) :=
  (𝔼 A, ⟪u, R A⟫ ^ 2) / N

noncomputable def component (u : U) :=
  𝔼 A, ⟪u, R A⟫ * sample g p A u.val

theorem direction (u : U) (hu : ‖u‖ = 1) :
    (component g p χ D L u)^2 ≤ power g p χ D L u / (2:ℝ)^n := by
  refine (Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun A ↦ ⟪u, R A⟫) (fun A ↦ sample g p A u.val)).trans_eq ?_
  rw [second, hu, one_pow, power]
  ring

variable (b : OrthonormalBasis ι ℝ (imageSpace g p χ D L))

theorem expand :
    2 * (Direct.curve g p χ D ∅ - 2 * gap g p χ D L) =
      ∑ i, component g p χ D L (b i) := by
  rw [← row_gap]
  unfold component
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  let f := (sample g p A).comp (imageSpace g p χ D L).subtype
  change f (R A) = _
  conv_lhs => rw [← b.sum_repr' (R A), map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

theorem directional :
    |Direct.curve g p χ D ∅ - 2 * gap g p χ D L| ≤
      (∑ i, Real.sqrt (power g p χ D L (b i) / (2:ℝ)^n)) / 2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm]
  have he (x : ℝ) : 2 * |x| = |2*x| := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [he, expand g p χ D L b]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact direction g p χ D L _ (b.orthonormal.norm_eq_one i)

noncomputable def total := (𝔼 A, ‖R A‖^2) / N

theorem parseval : ∑ i, power g p χ D L (b i) = total g p χ D L := by
  unfold power total
  rw [← Finset.sum_div, ← Finset.expect_sum_comm]
  simp_rw [b.sum_sq_inner_right]

theorem weighted :
    (Direct.curve g p χ D ∅ - 2 * gap g p χ D L)^2 ≤
      (rank g p χ D L : ℝ) * (total g p χ D L / 4) / 2^n := by
  let B := stdOrthonormalBasis ℝ (imageSpace g p χ D L)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1:ℝ))
    (fun i ↦ component g p χ D L (B i))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_fin, mul_one, image_rank] at h
  have hs := h.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ direction g p χ D L _ (B.orthonormal.norm_eq_one i))
    (by positivity))
  rw [← expand g p χ D L B, ← Finset.sum_div, parseval, mul_pow] at hs
  rw [← mul_div_assoc] at hs
  convert (div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 4)) using 1 <;> ring

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Shear
