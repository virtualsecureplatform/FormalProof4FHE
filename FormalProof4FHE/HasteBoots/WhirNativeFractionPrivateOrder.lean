module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionPrivateLength

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionPrivateOrder
open MeasureTheory WhirDynamicFiber
open WhirNativeFractionSaltOrder (complete permutation)
open scoped Classical
noncomputable section

variable {n : ℕ} {X : Type} (a : Fin n → X) (l : List (Fin n))

/-- Serialize a bank of stopped jobs by order of first use. Return the
unused suffix in slot order. Only the nodup case is used. -/
def arrange (j : Fin n) : X := ((complete l).map a)[j.val]?.getD (a j)

theorem arranged (once : l.Nodup) : List.ofFn (arrange a l) = (complete l).map a := by
  have len := (permutation l once).length_eq.trans List.length_finRange
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_map,len]
  intro i hi hj
  rw [List.getElem_ofFn,arrange,List.getElem?_eq_getElem hj]
  rfl

theorem undo (once : l.Nodup) (b : Fin n → X) (same : arrange a l = arrange b l) : a = b := by
  have serial := congrArg List.ofFn same
  rw [arranged a l once,arranged b l once] at serial
  funext i
  exact List.map_inj_left.mp serial i ((permutation l once).mem_iff.mpr (List.mem_finRange i))

variable [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem equalMass (once : l.Nodup) : iid μ n {arrange a l} = iid μ n {a} := by
  simp only [iid,Measure.pi_singleton,← List.prod_ofFn]
  let score := fun x : X => μ {x}
  have eq := (permutation l once).map (score ∘ a)
  change (List.ofFn (score ∘ arrange a l)).prod = (List.ofFn (score ∘ a)).prod
  rw [← List.map_ofFn,arranged a l once,List.map_map,List.ofFn_eq_map]
  exact eq.prod_eq

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionPrivateOrder
