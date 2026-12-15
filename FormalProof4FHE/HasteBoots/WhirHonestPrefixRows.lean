module
public import FormalProof4FHE.HasteBoots.WhirHonestLinearRows

@[expose] public section
/-! Every installed equation either reads the GKR prefix only or
is the original template equation at that very position. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPrefixRows
open WhirAuxLinear (Equation)
open WhirAuxBuilder (Linear zeroTerms)
open WhirStageWeights (Fits)
open WhirLookupRegistration (Setup)
open WhirGkrCircuit (Plan spec design full)
open WhirTopCircuit (base)
open WhirTerminalCircuit (Layout built)
open WhirLiftTerminal (Stage fill)
open WhirTerminalMachine (Job)
open WhirStageAllocation (Mask Space build)
open WhirLiftSource (Lift)
open WhirPbsPlacement (assembled gateEnd)
open WhirHonestGateBounds (Within stop)
open WhirMultiplicity (circuit)
noncomputable section

variable {n m k limit : ℕ} {br ks : Setup}

def Covered (bound : ℕ) (old new : Equation) :=
  Fits (bound*4) new.gate ∨ new = old

theorem write {I : Type} (pos : I → Fin n) (row : I → Linear m)
    (prev : Fin n → Linear m) (i : Fin n) (old : Equation)
    (fresh : ∀ j, Within limit (row j))
    (rest : Covered limit old (prev i).row) :
    Covered limit old (Function.extend pos row prev i).row := by
  classical
  rw [Function.extend_def]
  split
  · exact Or.inl (fresh _)
  · exact rest

theorem gkr (p : Plan br ks n m k) (i : Fin n) (old : Equation)
    (rest : Covered (stop p.right) old (p.template.equations i)) :
    Covered (stop p.right) old ((circuit (spec p)).equations i) := by
  change Covered _ _ (WhirMultiplicity.equations (spec p) i)
  unfold WhirMultiplicity.equations
  split
  · exact Or.inl (zeroTerms _)
  split
  · exact Or.inl (zeroTerms _)
  change Covered _ _ (WhirAuxBuilder.patchedRow (full p) (base (design p)) i).row
  unfold WhirAuxBuilder.patchedRow
  exact write _ _ _ i old (WhirHonestGateBounds.patch p) rest

theorem terminal (l : Layout br ks n m k) (i : Fin n) (old : Equation)
    (rest : Covered limit old (l.plan.template.equations i)) :
    Covered limit old ((built l).template.equations i) := by
  change Covered _ _ (WhirTerminalCircuit.table l i).row
  unfold WhirTerminalCircuit.table
  apply write
  · rintro (j|j)
    · exact WhirHonestLinearRows.terminal _ _ j
    · exact WhirHonestLinearRows.terminal _ _ j
  · exact rest

theorem lifted (d : Stage br ks n m k) (i : Fin n) (old : Equation)
    (rest : Covered limit old (d.job.layout.plan.template.equations i)) :
    Covered limit old ((fill d).layout.plan.template.equations i) := by
  change Covered _ _ (WhirLiftTerminal.table d i).row
  unfold WhirLiftTerminal.table
  apply write
  · rintro (j|j)
    · exact WhirHonestLinearRows.lift _ _ d.left j
    · exact WhirHonestLinearRows.lift _ _ d.right j
  · exact rest

theorem covered (j : Job br ks n m k) (s : Space j) (a b : Mask)
    (left : Lift j.layout.plan.left j.layout.left.data)
    (right : Lift j.layout.plan.right j.layout.right.data) (i : Fin n) :
    Covered (gateEnd j) (j.layout.plan.template.equations i)
      ((assembled j s a b left right).equations i) := by
  let d := build j s a b left right
  apply gkr (built (fill d).layout) i
  apply terminal (fill d).layout i
  apply lifted d i
  change Covered _ _ (WhirStageAllocation.row j s a b i).row
  unfold WhirStageAllocation.row
  split
  · exact Or.inl (WhirHonestLinearRows.mask a)
  split
  · exact Or.inl (WhirHonestLinearRows.mask b)
  · exact Or.inr rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestPrefixRows
