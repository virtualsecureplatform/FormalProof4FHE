module
public import FormalProof4FHE.HasteBoots.WhirHonestGkrRows
public import FormalProof4FHE.HasteBoots.WhirHonestTerminalRows

@[expose] public section
/-! Assemble the verifier equations from the unmasked checks.
The two multiplicity words are determined by the auxiliary memory. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestBaseRows
open WhirOtp (Memory pad)
open WhirAuxBuilder (Linear value)
open WhirLookupRegistration (Setup)
open WhirMultiplicity (Registration lhs weight emitted circuit)
open WhirGkrCircuit (Plan spec full design)
open WhirHonestGkrRows (Trace)
open WhirHonestTerminalRows (Folded)
open WhirLiftTerminal (Stage fill)
open WhirTerminalCircuit (Layout built)
open WhirMultiProof (extValue)
open WhirGateLayout (Circuit)
noncomputable section

variable {n m k : ℕ} {br ks : Setup} (a g : Memory)

def Satisfied (t : Circuit n m k) := ∀ i, (t.equations i).value a g = 0

theorem write {I : Type} (pos : I → Fin n) (row : I → Linear m) (prev : Fin n → Linear m)
    (fresh : ∀ j, value a g (row j) = 0) (rest : ∀ j, value a g (prev j) = 0) (i : Fin n) :
    value a g (Function.extend pos row prev i) = 0 := by
  classical
  rw [Function.extend_def]
  split
  · exact fresh _
  · exact rest i

def claim (r : Registration) :=
  lhs r a + (∑ j : Fin r.length, a (r.off+j.val) • weight r j) + pad a (r.off+r.length)

theorem multiplicity (r : Registration) :
    (WhirMultiplicity.equation r (claim a r)).value a g = 0 := by
  rw [emitted,claim]
  ring

structure Gkr (p : Plan br ks n m k) : Prop where
  left : Trace a p.left
  right : Trace a p.right
  brWord : extValue (p.claims 0) = claim a (spec p).br
  ksWord : extValue (p.claims 1) = claim a (spec p).ks

theorem gkr (p : Plan br ks n m k) (ok : Gkr a p)
    (correct : WhirGateCubic.Correct (circuit (spec p)) a g) (rest : Satisfied a g p.template) :
    Satisfied a g (circuit (spec p)) := by
  intro i
  change (WhirMultiplicity.equations (spec p) i).value a g = 0
  unfold WhirMultiplicity.equations
  split
  · change (WhirMultiplicity.equation (spec p).br (extValue (p.claims 0))).value a g = 0
    rw [ok.brWord]
    exact multiplicity _ _ _
  split
  · change (WhirMultiplicity.equation (spec p).ks (extValue (p.claims 1))).value a g = 0
    rw [ok.ksWord]
    exact multiplicity _ _ _
  change value a g (WhirAuxBuilder.patchedRow (full p) (WhirTopCircuit.base (design p)) i) = 0
  unfold WhirAuxBuilder.patchedRow
  apply write
  · exact WhirHonestGkrRows.rows a g p ok.left ok.right correct
  · exact rest

structure Terminal (l : Layout br ks n m k) : Prop where
  left : WhirGkrTerminal.Valid l.plan.left l.left.data a
  right : WhirGkrTerminal.Valid l.plan.right l.right.data a

theorem terminal (l : Layout br ks n m k) (ok : Terminal a l)
    (rest : Satisfied a g l.plan.template) : Satisfied a g (built l).template := by
  intro i
  change value a g (WhirTerminalCircuit.table l i) = 0
  unfold WhirTerminalCircuit.table
  apply write
  · rintro (j|j)
    · exact WhirHonestTerminalRows.terminal a g _ _ ok.left j
    · exact WhirHonestTerminalRows.terminal a g _ _ ok.right j
  · exact rest

structure Lifts (d : Stage br ks n m k) : Prop where
  left : Folded a d.job.layout.plan.left d.job.layout.left.data d.left
  right : Folded a d.job.layout.plan.right d.job.layout.right.data d.right

theorem lifted (d : Stage br ks n m k) (ok : Lifts a d)
    (rest : Satisfied a g d.job.layout.plan.template) : Satisfied a g (fill d).layout.plan.template := by
  intro i
  change value a g (WhirLiftTerminal.table d i) = 0
  unfold WhirLiftTerminal.table
  apply write
  · rintro (j|j)
    · exact WhirHonestTerminalRows.lifted a g _ _ _ ok.left j
    · exact WhirHonestTerminalRows.lifted a g _ _ _ ok.right j
  · exact rest

open WhirTerminalMachine (Job)
open WhirStageAllocation (Mask Space build)
open WhirLiftSource (Lift)
open WhirPbsPlacement (assembled)
open WhirPbsWord (memory correct)

variable (j : Job br ks n m k) (s : Space j) (l r : Mask)
    (x : Lift j.layout.plan.left j.layout.left.data)
    (y : Lift j.layout.plan.right j.layout.right.data)

def Masked (u : Mask) := u.rhs = WhirOtp.eval a u.ts

theorem masks (hl : Masked a l) (hr : Masked a r)
    (rest : Satisfied a g j.layout.plan.template) :
    Satisfied a g (WhirStageAllocation.patch j s l r).layout.plan.template := by
  intro i
  change value a g (WhirStageAllocation.row j s l r i) = 0
  unfold WhirStageAllocation.row
  split
  · exact WhirHonestTerminalRows.mask a g l hl
  split
  · exact WhirHonestTerminalRows.mask a g r hr
  · exact rest i

structure Checks : Prop where
  left : Masked a l
  right : Masked a r
  folds : Lifts a (build j s l r x y)
  terminal : Terminal a j.layout
  gkr : Gkr a j.layout.plan

theorem assembledValid (ok : Checks a j s l r x y)
    (rest : Satisfied a (memory (assembled j s l r x y) a) j.layout.plan.template) :
    WhirRadixRows.Valid (assembled j s l r x y) a (memory (assembled j s l r x y) a) := by
  let d := build j s l r x y
  refine ⟨?_,correct _ _⟩
  apply gkr a _ (built (fill d).layout) ⟨ok.gkr.left,ok.gkr.right,
    ok.gkr.brWord,ok.gkr.ksWord⟩ (correct _ _)
  apply terminal a _ (fill d).layout ⟨ok.terminal.left,ok.terminal.right⟩
  apply lifted a _ d ok.folds
  exact masks a _ j s l r ok.left ok.right rest

end
end FormalProof4FHE.HasteBoots.WhirHonestBaseRows
