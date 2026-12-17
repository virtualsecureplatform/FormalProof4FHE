import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleParityLaw

/-! # Walsh characters of a parity-preserving resampling -/

open OracleComp
open scoped FormalProof4FHE BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired
open Prediction Parity Interaction GSWSampling GSWSelfKey Tangent Tangent.Clique
  Extrapolate

variable {n m d l : ℕ}
local notation "B" => Bits n


theorem average_xor (W : Groups l) (s : Bits l) (w : Bits l × Bits l) :
    (𝔼 y, (walsh (combine w.1 w.2) (replace W s y) : ℝ)) =
    (walsh (combine w.1 w.2) s : ℝ) * Sides.avoid (Shared.disagreement w) W := by
  unfold Sides.avoid monomialAt
  split
  next h =>
    have he (y : Bits l) : walsh (combine w.1 w.2) (replace W s y) =
        walsh (combine w.1 w.2) s := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ W
      · have heq : w.1 i = w.2 i := by
          by_contra hh
          exact Finset.mem_compl.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)) hi
        simp [combine,heq]
      simp [replace,hi]
    simp only [he, Finset.expect_const Finset.univ_nonempty,mul_one]
  next h =>
    simp only [Finset.subset_iff, Finset.mem_compl, not_forall, not_not] at h
    obtain ⟨i,hi,hi'⟩ := h
    have hn := (Finset.mem_filter.mp hi).2
    rw [mul_zero]
    apply free_bit _ _ _ i hi'
    unfold combine
    cases hx : w.1 i <;> cases hy : w.2 i <;> simp_all


variable (e : Fin l ⊕ Fin l ≃ Fin n)

def halves (w : B × B) :=
  (first e (combine w.1 w.2),second e (combine w.1 w.2))

def splitPairs (w : B × B) := Shared.disagreement (halves e w)

theorem character (a b : Bits l) (z : B) :
    (walsh z (joinKey e (a,b)) : ℝ) =
      (walsh (first e z) b : ℝ) * walsh (combine (first e z) (second e z)) a := by
  rw [← Int.cast_mul]
  congr 1
  unfold walsh
  rw [← e.prod_comp (fun i ↦ bitSign (z i && joinKey e (a,b) i)),
    Fintype.prod_sum_type,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [joinKey,keys,keyPerm,Restriction.join,Equiv.trans_apply,Equiv.coe_fn_mk,
    Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,first,second,combine]
  cases z (e (.inl i)) <;> cases z (e (.inr i)) <;> cases a i <;> cases b i <;> rfl

theorem average_at (W : Groups l) (s : B) (f : B → B → ℝ) (w : B × B) :
    (𝔼 y, atSecret (refresh e W s y) f w) =
      atSecret s f w * Sides.avoid (splitPairs e w) W := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (joinKey e).surjective s
  simp only [refreshed,atSecret,mul_assoc,Shared.product,← Finset.mul_expect]
  simp only [character,← Finset.mul_expect,mul_assoc]
  have he := average_xor W a (halves e w)
  simp only [splitPairs,halves] at *
  rw [he]

variable (fit : d * (m*m) ≤ n) {q : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p

noncomputable def face (W : Groups l) (S T : Groups m) :=
  changeAt e g p χ D W (strip fit true S) (strip fit false T)

theorem expansion (W : Groups l) (S T : Groups m) :
    face e fit g p χ D W S T =
      ∑ w : B × B, ((amplitude g p χ D w * Sides.avoid (splitPairs e w) W) *
        Sides.avoid (touched fit true w.1) S) * Sides.avoid (touched fit false w.2) T := by
  simp only [amplitude, Finset.expect_mul, ← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  have he (y : Bits l) :
      score (Twin.fixed χ M s) (control g p D (strip fit true S) (strip fit false T)
        (refresh e W s y)) - score (Twin.fixed χ M s) (liftObserver g n p D) =
        ∑ w : B × B, (atSecret (refresh e W s y) (response g p χ D s) w *
          Sides.avoid (touched fit true w.1) S) * Sides.avoid (touched fit false w.2) T := by
    rw [← average fit S T (refresh e W s y) (response g p χ D s),control,Direct.Square.mix_score,
      ← Finset.univ_product_univ, Finset.expect_product]
    simp only [response, Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
  rw [anchor,Direct.Square.mix_score]
  have he' := congrArg (fun f : Bits l → ℝ ↦ 𝔼 y, f y) (funext he)
  simp only [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty,
    Finset.expect_sum_comm, ← Finset.expect_mul,average_at] at he'
  exact he'

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired
