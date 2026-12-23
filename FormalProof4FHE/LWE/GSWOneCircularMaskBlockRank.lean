import FormalProof4FHE.LWE.GSWOneCircularMaskBlockVariance

/-! # The block changes factor through the complete quadratic changes -/

open Matrix OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Block
open Restriction Prediction GSWSelfKey GSWSampling Tangent.Clique

variable {q d n : ℕ} [NeZero q] (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
  (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Mat" => Masks q n M
local notation "V" => (Fin M → ZMod q)
local notation "W" => EuclideanSpace ℝ (Bits n × V)
local notation "L" => Layout.affine g n p

def restrictBits (s : Bits n) :=
  join e Bool (((join e Bool).symm s).1, fun _ ↦ false)

theorem internal_eq (s : Bits n) :
    Shear.missing g p L (restrictBits e s) = inside e g p s := by
  have hz : (known (q := q) e (fun _ ↦ false)) = 0 := by
    funext i
    obtain ⟨v,rfl⟩ := e.surjective i
    cases v <;> simp [known, join, binaryEmbed]
  rw [Shear.quadratic, restrictBits, Restriction.split, hz, add_zero]
  rfl

noncomputable def restrictRows : (Bits n → V → ℝ) →ₗ[ℝ] W where
  toFun f := WithLp.toLp 2 (fun i : Bits n × V ↦
    f (restrictBits e i.1) (i.2 + exterior e g p i.1) / 2)
  map_add' x y := by ext; simp [add_div]
  map_smul' c x := by ext; simp [mul_div_assoc]

theorem factor (A : Mat) :
    restrictRows e g p (Shear.changes g p L (centered g p χ D A)) =
      values e g p χ D A := by
  ext i
  let s := i.1
  let x := i.2
  change ((2 * smooth g p χ D A (x + exterior e g p s +
    Shear.missing g p L (restrictBits e s)) - 1) -
    (2 * smooth g p χ D A (x + exterior e g p s) - 1)) / 2 =
    smooth g p χ D A (x + Direct.signal g p s ∅) - smooth g p χ D A (x + exterior e g p s)
  rw [internal_eq, add_assoc, exterior, sub_add_cancel]
  ring

theorem rank_le :
    rank e g p χ D ≤ Shear.rank g p χ D L := by
  have h : space e g p χ D ≤ (Shear.space g p χ D L).map (restrictRows e g p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨A,rfl⟩
    exact ⟨_, Submodule.subset_span (Set.mem_range_self A), factor e g p χ D A⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)

noncomputable def cost :=
  LearningWithErrors.realAdvantage (binary d M χ) (test e g p D)

theorem finite :
    advantage g n p χ D ≤ 2 * cost e g p χ D +
      Real.sqrt ((rank e g p χ D : ℝ) * variance e g p χ D / 2^n) := by
  have he : cost e g p χ D = |gap e g p χ D| := by
    rw [cost, advantage_eq_boolDistAdvantage]
    rfl
  have ht : |2 * gap e g p χ D| = 2 * |gap e g p χ D| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [← Direct.origin, he, add_comm, ← ht]
  have h := abs_sub_le (Direct.curve g p χ D ∅) (2 * gap e g p χ D) 0
  rw [sub_zero, sub_zero] at h
  refine h.trans (add_le_add (Real.le_sqrt_of_sq_le ?_) le_rfl)
  rw [sq_abs]
  exact weighted e g p χ D

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Block
