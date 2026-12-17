import FormalProof4FHE.LWE.GSWOneCircularMaskPairRank

/-! # Second moment for one product with all other phases retained -/

open Matrix OracleComp
open scoped FormalProof4FHE BigOperators ENNReal RealInnerProductSpace
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Block.PairRank
open Restriction Prediction GSWSampling GSWSelfKey

variable {q d n : ℕ} [NeZero q] (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
  (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q)) (D : Observer g n p)
  (u : Triangle.Index d)
local notation "M" => errorCount g n p
local notation "Mat" => Masks q n M
local notation "V" => (Fin M → ZMod q)
local notation "E" => EuclideanSpace ℝ V
local notation "H" => step e g p u

def gate (s : Bits n) : Bool :=
  s (e (.inl (Half.pair u).1)) && s (e (.inl (Half.pair u).2))

noncomputable def derivative : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f y := f (y + H) - f y
  map_add' x y := by ext; simp; ring
  map_smul' c x := by ext; simp [mul_sub]

noncomputable def body :=
  (rows e g p χ D u).map (WithLp.linearEquiv 2 ℝ (V → ℝ)).symm.toLinearMap

local notation "U" => body e g p χ D u

theorem from_body (x : U) : ∃ f : V → ℝ, ∀ y, x.val y = f (y + H) - f y := by
  have hs : rows e g p χ D u ≤ LinearMap.range (derivative e g p u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨A,rfl⟩
    exact ⟨smooth g p χ D A,rfl⟩
  obtain ⟨f,hf,he⟩ := x.property
  obtain ⟨y,rfl⟩ := hs hf
  exact ⟨y,fun v ↦ by rw [← he]; rfl⟩

noncomputable def point (A : Mat) : U :=
  ⟨_, _, Submodule.subset_span (Set.mem_range_self A), rfl⟩

variable (β : Bits n → Fin (errorCount g n p) → ZMod q)

noncomputable def read (x : U) (s : Bits n) (A : Mat) :=
  if gate e u s then x.val (vecMul (binaryEmbed s) A + β s) else 0

local notation "F" => read e g p χ D u β

theorem cross (x : U) (s t : Bits n) (i : Fin n) (hs : s i = true) (ht : t i = false) :
    (𝔼 A : Mat, F x s A * F x t A) = 0 := by
  by_cases h : gate e u s = true
  · let Q : Mat := fun j ↦ if j = i then H else 0
    have hu : vecMul (binaryEmbed s) Q = H := by
      funext j
      simp [vecMul, dotProduct, Q, ite_apply, mul_ite, binaryEmbed, hs]
    have hv : vecMul (binaryEmbed t) Q = 0 := by
      funext j
      simp [vecMul, dotProduct, Q, ite_apply, mul_ite, binaryEmbed, ht]
    obtain ⟨f,hf⟩ := from_body e g p χ D u x
    simp only [read, h, ite_true, hf, sub_mul, Finset.expect_sub_distrib]
    apply sub_eq_zero.mpr
    refine Fintype.expect_equiv (Equiv.addRight Q) _ _ fun A ↦ ?_
    simp only [Equiv.coe_addRight, vecMul_add, hu, hv, add_zero]
    rw [add_right_comm _ (β s)]
  simp [read,h]

theorem off (x : U) (s t : Bits n) (hne : s ≠ t) :
    (𝔼 A : Mat, F x s A * F x t A) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  cases hs : s i <;> cases ht : t i <;> simp [hs,ht] at hi
  · simp_rw [mul_comm (F x s _)]
    exact cross e g p χ D u β x t s i ht hs
  exact cross e g p χ D u β x s t i hs ht

noncomputable def eval (A : Mat) : U →ₗ[ℝ] ℝ where
  toFun x := 𝔼 s, F x s A
  map_add' x y := by
    rw [← Finset.expect_add_distrib]
    refine Finset.expect_congr rfl fun s _ ↦ ?_
    unfold read
    split <;> simp
  map_smul' c x := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_expect]
    refine Finset.expect_congr rfl fun s _ ↦ ?_
    unfold read
    split <;> simp

theorem diag (x : U) (s : Bits n) :
    (𝔼 A : Mat, (F x s A)^2) ≤ ‖x‖^2 / (Fintype.card V : ℝ) := by
  by_cases h : gate e u s = true
  · have hs := (Bool.and_eq_true _ _ |>.mp h).1
    simp only [read, h, ite_true]
    rw [Mask.uniform s _ hs (fun v : V ↦ x.val v ^ 2) (β s),
      Fintype.expect_eq_sum_div_card]
    change _ ≤ ‖x.val‖^2 / _
    simp [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs]
  simp [read,h]
  positivity

theorem moment (x : U) :
    (𝔼 A : Mat, (eval e g p χ D u β A x)^2) ≤
      (‖x‖^2 / (Fintype.card V : ℝ)) / (2:ℝ)^n := by
  change (𝔼 A : Mat, (𝔼 s, F x s A)^2) ≤ _
  conv_lhs => simp only [sq, Finset.expect_mul, Finset.mul_expect]
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_
  rw [Finset.expect_comm, Fintype.expect_eq_sum_div_card, Finset.sum_eq_single s]
  · rw [show (Fintype.card (Bits n) : ℝ) = 2^n by simp [Bits]]
    simp_rw [← sq]
    exact div_le_div_of_nonneg_right (diag e g p χ D u β x s) (by positivity)
  · exact fun t _ h ↦ off e g p χ D u β x t s h
  · simp

noncomputable def size := (𝔼 A, ‖point e g p χ D u A‖^2) / (Fintype.card V : ℝ)

theorem size_eq : size e g p χ D u =
    𝔼 A : Mat, 𝔼 y : V, (smooth g p χ D A (y + H) - smooth g p χ D A y)^2 := by
  simp only [size, div_eq_mul_inv, Finset.expect_mul]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  change ‖(point e g p χ D u A).val‖^2 * _ = _
  rw [PiLp.norm_sq_eq_of_L2, Fintype.expect_eq_sum_div_card, div_eq_mul_inv]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

theorem weighted :
    (𝔼 A, eval e g p χ D u β A (point e g p χ D u A))^2 ≤
      (localRank e g p χ D u : ℝ) * size e g p χ D u / 2^n := by
  let b := stdOrthonormalBasis ℝ (body e g p χ D u)
  let c := fun i A ↦ ⟪b i, point e g p χ D u A⟫
  let t := fun i A ↦ eval e g p χ D u β A (b i)
  let a := fun i ↦ 𝔼 A, c i A * t i A
  have he : (𝔼 A, eval e g p χ D u β A (point e g p χ D u A)) = ∑ i, a i := by
    unfold a
    rw [← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun A _ ↦ ?_
    conv_lhs => rw [← b.sum_repr' (point e g p χ D u A), map_sum]
    simp only [map_smul, smul_eq_mul]
    rfl
  have hu (i) : (a i)^2 ≤ (𝔼 A, (c i A)^2) / (Fintype.card V : ℝ) / 2^n := by
    refine (Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (c i) (t i)).trans ?_
    refine (mul_le_mul_of_nonneg_left (moment e g p χ D u β (b i))
      (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq ?_
    rw [b.orthonormal.norm_eq_one, one_pow]
    ring
  rw [he]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1:ℝ)) a
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_fin, mul_one] at hs
  refine hs.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hu i)
    (by positivity)).trans_eq ?_)
  rw [← Finset.sum_div, ← Finset.sum_div, ← Finset.expect_sum_comm]
  have hr : Module.finrank ℝ U = localRank e g p χ D u :=
    (WithLp.linearEquiv 2 ℝ (V → ℝ)).symm.finrank_map_eq _
  simp only [c, b.sum_sq_inner_right, hr, size, mul_div_assoc]

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Block.PairRank
