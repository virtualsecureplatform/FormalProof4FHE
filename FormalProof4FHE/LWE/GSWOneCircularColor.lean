import FormalProof4FHE.LWE.GSWOneCircularRestore
import FormalProof4FHE.LWE.GSWOneCircularInteraction

/-! # Grouping interactions by the colors of the rows they use -/

open scoped BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Color
open Interaction

abbrev Palette (r : ℕ) := Bool × Fin r
abbrev Labels (r : ℕ) := Finset (Palette r)

variable {r n : ℕ} (F : Groups n → ℝ)

def retain (φ : Fin n → Palette r) (U : Labels r) :=
  Finset.univ.filter fun i ↦ φ i ∈ U

noncomputable def response (U : Labels r) :=
  𝔼 φ : Fin n → Palette r, F (retain φ U)

noncomputable def mass (V : Labels r) :=
  𝔼 φ : Fin n → Palette r,
    ∑ S : Groups n, if S.image φ = V then coeff F S else 0

theorem decompose (U : Labels r) :
    response F U = ∑ V ∈ U.powerset, mass F V := by
  unfold response mass
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun φ _ ↦ ?_
  rw [expand F (retain φ U), Finset.sum_comm (s := U.powerset)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h : S ⊆ retain φ U ↔ S.image φ ⊆ U := by
    simp [Finset.subset_iff, retain]
  simp [monomialAt, h]

theorem cancel {α : Type} [DecidableEq α] (V U : Finset α) :
    (∑ W ∈ U.powerset, if V ⊆ U \ W then (-1 : ℝ)^W.card else 0) =
      if V = U then 1 else 0 := by
  by_cases hv : V ⊆ U
  · have hf : U.powerset.filter (fun W ↦ V ⊆ U \ W) = (U \ V).powerset := by
      ext W
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, Finset.mem_sdiff]
      constructor
      · rintro ⟨hw,h⟩ i hi
        exact ⟨hw hi,fun hv' ↦ (h hv').2 hi⟩
      · intro hw
        exact ⟨fun _ hi ↦ (hw hi).1,fun _ hi ↦ ⟨hv hi,fun hw' ↦ (hw hw').2 hi⟩⟩
    rw [← Finset.sum_filter, hf]
    have he : U \ V = ∅ ↔ V = U := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h ↦ Finset.Subset.antisymm hv h,fun h ↦ h ▸ Finset.Subset.refl _⟩
    have hz := Finset.sum_powerset_neg_one_pow_card (x := U \ V)
    simp only [he] at hz
    exact_mod_cast hz
  · rw [ite_eq_right (show V ≠ U by rintro rfl; exact hv le_rfl)]
    exact Finset.sum_eq_zero fun W _ ↦ ite_eq_right fun h ↦ hv (h.trans Finset.sdiff_subset)

theorem inversion (U : Labels r) :
    mass F U = ∑ W ∈ U.powerset, (-1:ℝ)^W.card * response F (U \ W) := by
  have he (X : Labels r) : response F X =
      ∑ V : Labels r, if V ⊆ X then mass F V else 0 := by
    rw [decompose, ← Finset.sum_filter]
    congr 1
    ext
    simp
  simp_rw [he, Finset.mul_sum]
  rw [Finset.sum_comm]
  have ht (V : Labels r) :
      (∑ W ∈ U.powerset, (-1:ℝ)^W.card * (if V ⊆ U \ W then mass F V else 0)) =
        if V = U then mass F V else 0 := by
    have hh := congrArg (fun x ↦ x * mass F V) (cancel V U)
    simpa only [Finset.sum_mul, ite_mul, zero_mul, one_mul, mul_ite, mul_zero] using hh
  simp_rw [ht]
  simp

noncomputable def tail (r : ℕ) :=
  ∑ V ∈ Finset.univ.filter (fun V : Labels r ↦ r < V.card), mass F V

theorem tail_eq (r : ℕ) :
    tail F r = 𝔼 φ : Fin n → Palette r,
      ∑ S ∈ Finset.univ.filter (fun S : Groups n ↦ r < (S.image φ).card), coeff F S := by
  unfold tail mass
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun φ _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp

theorem bound [NeZero r] (ε : ℝ) (he : 0 ≤ ε)
    (hb : ∀ U : Labels r, U.card ≤ r → |response F U| ≤ ε) :
    |F Finset.univ - tail F r| ≤ 8^r * ε := by
  have hf : F Finset.univ = response F (Finset.univ : Labels r) := by
    simp [response, retain]
  have hd (V : Labels r) (hv : V.card ≤ r) : |mass F V| ≤ 2^r * ε := by
    rw [inversion]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ ε) fun W _ ↦ ?_).trans ?_
    · simpa [abs_mul] using hb (V \ W) ((Finset.card_le_card Finset.sdiff_subset).trans hv)
    · simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.cast_pow,
        Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hv) he
  rw [hf, decompose, Finset.powerset_univ, tail,
    ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun V : Labels r ↦ r < V.card) (f := mass F), add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ ↦ 2^r * ε) fun V hv ↦
    hd V (le_of_not_gt (Finset.mem_filter.mp hv).2)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _))
    (by positivity)).trans ?_
  simp only [Finset.card_univ, Labels, Palette, Fintype.card_finset, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_mul, ← mul_assoc, ← mul_pow]
  norm_num

def first (r j : ℕ) : Finset (Fin r) := Finset.univ.filter fun i ↦ i.val < j

theorem relabel (U : Labels r) (hu : U.card ≤ r) :
    ∃ E : Equiv.Perm (Palette r), ∀ x,
      E x ∈ U ↔ x.1 = false ∧ x.2 ∈ first r U.card := by
  let J := first r U.card
  let V := ({false} : Finset Bool) ×ˢ J
  have hv : Fintype.card ↥V = Fintype.card ↥U := by
    rw [Fintype.card_coe, Fintype.card_coe]
    unfold V J
    rw [Finset.card_product, Finset.card_singleton, one_mul, first,
      Fin.card_filter_val_lt, min_eq_right hu]
  let e := Fintype.equivOfCardEq hv
  refine ⟨e.extendSubtype,fun x ↦ ?_⟩
  have he : e.extendSubtype x ∈ U ↔ x ∈ V :=
    ⟨fun hx ↦ by_contra fun h ↦ e.extendSubtype_not_mem x h hx,
     fun h ↦ e.extendSubtype_mem x h⟩
  simpa only [V, Finset.mem_product, Finset.mem_singleton] using he

theorem average (U : Labels r) (hu : U.card ≤ r) :
    response F U = 𝔼 t : Fin n → Fin r, 𝔼 w : Fin n → Bool,
      F (Finset.univ.filter fun i ↦ w i = false ∧ t i ∈ first r U.card) := by
  let J := first r U.card
  obtain ⟨E,hE⟩ := relabel U hu
  let P : ((Fin n → Fin r) × (Fin n → Bool)) ≃ (Fin n → Palette r) :=
    { toFun := fun x i ↦ E (x.2 i,x.1 i)
      invFun := fun φ ↦ (fun i ↦ (E.symm (φ i)).2, fun i ↦ (E.symm (φ i)).1)
      left_inv := by intro x; simp
      right_inv := by intro φ; funext i; simp }
  have he : response F U = 𝔼 x : (Fin n → Fin r) × (Fin n → Bool),
      F (Finset.univ.filter fun i ↦ x.2 i = false ∧ x.1 i ∈ J) := by
    symm
    exact Fintype.expect_equiv P _ _ (fun x ↦ by simp [P, retain, hE, J])
  rw [he, ← Finset.univ_product_univ, Finset.expect_product]

end FormalProof4FHE.LWE.GSWOneCircular.Color
