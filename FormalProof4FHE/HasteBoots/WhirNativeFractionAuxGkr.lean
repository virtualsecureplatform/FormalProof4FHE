module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionAuxSplit

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionAuxGkr

open WhirGoldFour (K)
open WhirOtp (Memory Terms eval block pad scaled joined eval_scaled eval_block eval_joined)
open WhirStageWeights (eval_append)
open WhirGateLayout (Circuit)
open WhirLookupRegistration (Setup)
open WhirGkrCircuit (Plan spec full design allRows)
open WhirAuxBuilder (Linear Patch)
open WhirMultiplicity (circuit Lookup)
noncomputable section

variable {n m k : ℕ} {s br ks : Setup} (a : Memory) (z : K)

open WhirNativeFractionAuxSplit (term total portion two splice blankTerm)
open WhirMultiplicity (equations equation)
open WhirAuxBuilder (install patchedRow Disjoint)
open WhirTopCircuit (base)

variable (l : Lookup n m k)

def mult : K := term a z l.brIndex (equation l.br 0).aux +
  term a z l.ksIndex (equation l.ks 0).aux

theorem separate (x : (l.template.equations l.brIndex).aux = [])
    (y : (l.template.equations l.ksIndex).aux = []) :
    total a z (circuit l) = mult a z l + total a z l.template := by
  let f := fun i => term a z i (equations l i).aux
  let g := fun i => term a z i (l.template.equations i).aux
  have u : f l.brIndex + f l.ksIndex = mult a z l := by
    unfold f equations
    rw [ite_eq_left (rfl : l.brIndex = _), ite_eq_right l.distinct.symm,
      ite_eq_left (rfl : l.ksIndex = _)]
    rfl
  refine (two _ _ l.distinct f g ?_ ?_ ?_).trans (congrArg (· + total a z l.template) u)
  · unfold g
    rw [x,blankTerm]
  · unfold g
    rw [y,blankTerm]
  · intro i h₁ h₂
    unfold f equations
    rw [ite_eq_right h₁,ite_eq_right h₂]

variable {I J : Type} [Fintype J] (p : Patch I J n m)

theorem patch (ok : Disjoint p l)
    (fresh : ∀ i, (l.template.equations (p.pos i)).aux = []) :
    total a z (install p l).template = portion a z p + total a z l.template := by
  refine splice p.pos ok.rows (fun i => term a z i (patchedRow p l i).row.aux)
    (fun i => term a z i (l.template.equations i).aux)
    (fun i => term a z (p.pos i) (p.eqn i).row.aux) ?_ ?_ ?_
  · intro i
    rw [patchedRow,ok.rows.extend_apply]
  · intro i
    rw [fresh,blankTerm]
  · intro i out
    rw [patchedRow,Function.extend_apply' _ _ _ out]

variable (d : Plan br ks n m k)

structure Clear : Prop where
  left : (d.template.equations d.left.stage.mult).aux = []
  right : (d.template.equations d.right.stage.mult).aux = []
  rows : ∀ i, (d.template.equations ((full d).pos i)).aux = []

def headerForm : K := mult a z (spec d) + portion a z (full d)

theorem parts (h : Clear d) :
    total a z (circuit (spec d)) = headerForm a z d + total a z d.template := by
  have old (i : Fin n) (off : ∀ j, (full d).pos j ≠ i) :
      ((spec d).template.equations i).aux = (d.template.equations i).aux := by
    change (patchedRow (full d) (base (design d)) i).row.aux = _
    rw [patchedRow,Function.extend_apply' _ _ _ (not_exists.mpr off)]
    rfl
  have x := (old _ (allRows d).br).trans h.left
  have y := (old _ (allRows d).ks).trans h.right
  rw [separate a z _ x y]
  exact (congrArg (mult a z (spec d) + ·) (patch a z _ _ (allRows d) h.rows)).trans
    (add_assoc _ _ _).symm

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionAuxGkr
