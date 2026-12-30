module
public import FormalProof4FHE.HasteBoots.HayateDesignExpansion
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
/-! Full-rank coordinate charts and row elimination for folded Wronskians. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module Polynomial
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {K N r : ℕ}


theorem has_minor {v : Fin r → Fin K → F} (li : LinearIndependent F v) :
    ∃ p, minor v p ≠ 0 := by
  let A := Matrix.of v
  have rank : A.rank = Fintype.card (Fin r) := LinearIndependent.rank_matrix (M := A) li
  rw [Matrix.rank_eq_finrank_span_cols,← finrank_pi F] at rank
  obtain ⟨s,sub,sp,ind⟩ := exists_linearIndependent F (Set.range A.col)
  have top := Submodule.eq_top_of_finrank_eq rank
  let b := Basis.mk ind (by rw [Subtype.range_coe,sp,top])
  let e := (Pi.basisFun F (Fin r)).indexEquiv b
  choose p hp using fun i : Fin r => sub (e i).property
  refine ⟨p,?_⟩
  let B := Matrix.of fun i j => v i (p j)
  have h : B.col = fun i => (e i).val := funext hp
  have h' : LinearIndependent F B.col := by
    rw [h]
    exact ind.comp _ e.injective
  exact ((Matrix.isUnit_iff_isUnit_det B).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp h')).ne_zero

theorem minor_injective {v : Fin r → Fin K → F} {p : Fin r → Fin K} (hp : minor v p ≠ 0) :
    Function.Injective p := by
  intro i j h
  by_contra ne
  exact hp (Matrix.det_zero_of_column_eq ne fun k => congrArg (v k) h)

theorem pivot_row {v : Fin r → Fin K → F} {p : Fin r → Fin K} (hp : minor v p ≠ 0)
    (i : Fin r) : ∃ j, v i j ≠ 0 := by
  by_contra! miss
  exact hp (Matrix.det_eq_zero_of_row_eq_zero i fun j => miss (p j))

def eliminate (v : Fin r → Fin K → F) (i j : Fin r) (a : F) :=
  Function.update v i (v i + a • v j)

theorem eliminate_minor (v : Fin r → Fin K → F) (p : Fin r → Fin K) {i j : Fin r}
    (ne : i ≠ j) (a : F) : minor (eliminate v i j a) p = minor v p := by
  let A := Matrix.of fun i j => v i (p j)
  have eq : Matrix.of (fun k l => eliminate v i j a k (p l)) =
      A.updateRow i (A i + a • A j) := by
    apply Matrix.ext
    intro k l
    by_cases h : k = i <;> simp [Matrix.updateRow_apply,h,eliminate,A]
  rw [minor,eq,Matrix.det_updateRow_add_smul_self A ne]
  rfl

theorem eliminate_wronskian (g : F) (v : Fin r → Fin K → F) {i j : Fin r}
    (ne : i ≠ j) (a : F) :
    wronskian g (eliminate v i j a) = wronskian g v := by
  rw [by_minors,by_minors]
  simp only [eliminate_minor v _ ne]

end
end FormalProof4FHE.HasteBoots.HayateDesign
