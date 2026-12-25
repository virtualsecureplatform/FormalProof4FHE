module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionAuxGkr

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionAuxTerminal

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

open WhirNativeFractionAuxSplit (term total splice blankTerm)
open WhirNativeFractionAuxGkr (Clear headerForm parts)
open WhirTerminalCircuit (Layout built location table row distinct beginAt)
open WhirLiftTerminal (Stage fill)
open WhirStageLedger (Gap)
open scoped Classical

variable (d : Stage br ks n m k)

def Hollow : Prop := ∀ i, ¬ Gap d i → (d.job.layout.plan.template.equations i).aux = []

theorem intact (h : Hollow d) (i : Fin n) (busy : ¬ Gap d i) :
    ((fill d).layout.plan.template.equations i).aux = [] := by
  have off : ¬ ∃ j, d.pos j = i := by
    rintro ⟨j,rfl⟩
    exact busy (WhirLiftTerminal.outside d j)
  change (WhirLiftTerminal.table d i).row.aux = []
  rw [WhirLiftTerminal.table,Function.extend_apply' _ _ _ off]
  exact h i busy

theorem reserved (i : Fin n) (e : i = d.job.layout.plan.left.stage.mult ∨
    i = d.job.layout.plan.right.stage.mult) : ¬ Gap d i ∧
    ¬ ∃ j, location (fill d).layout j = i := by
  have ord := d.job.layout.plan.equations
  have rm := d.job.layout.plan.right.equations
  constructor
  · unfold Gap
    omega
  · rintro ⟨j,hj⟩
    change location d.job.layout j = i at hj
    have bound := WhirTerminalCircuit.bounds d.job.layout j
    dsimp only [beginAt] at bound
    rw [hj] at bound
    omega

theorem clear (h : Hollow d) : Clear (built (fill d).layout) := by
  have outside (i : Fin n) (busy : ¬ Gap d i)
      (off : ¬ ∃ j, location (fill d).layout j = i) :
      ((built (fill d).layout).template.equations i).aux = [] := by
    change (table (fill d).layout i).row.aux = []
    rw [table,Function.extend_apply' _ _ _ off]
    exact intact d h i busy
  constructor
  · exact (reserved d _ (.inl rfl)).elim (outside _)
  · exact (reserved d _ (.inr rfl)).elim (outside _)
  · intro j
    apply outside
    · exact fun gap => WhirStageLedger.free d _ gap ⟨j,rfl⟩
    · rintro ⟨u,hu⟩
      exact WhirTerminalCircuit.untouched (fill d).layout u ⟨j,hu.symm⟩

variable (l : Layout br ks n m k)

def terminals := ∑ i, term a z (location l i) (row l i).row.aux
def lifts := ∑ i, term a z (d.pos i) (WhirLiftTerminal.row d i).row.aux

theorem terminalTerms (h : Hollow d) :
    total a z (built (fill d).layout).template =
      terminals a z d.job.layout + total a z (fill d).layout.plan.template := by
  let u := (fill d).layout
  refine splice (location u) (distinct u) (fun i => term a z i (table u i).row.aux)
    (fun i => term a z i (u.plan.template.equations i).aux)
    (fun i => term a z (location u i) (row u i).row.aux) ?_ ?_ ?_
  · intro i
    rw [table,(distinct u).extend_apply]
  · intro i
    have busy : ¬ Gap d (location u i) :=
      fun g => WhirStageLedger.free_terminal d _ g ⟨i,rfl⟩
    rw [show (u.plan.template.equations (location u i)).aux = [] from intact d h _ busy,
      blankTerm]
  · intro i out
    rw [table,Function.extend_apply' _ _ _ out]

theorem liftTerms (fresh : ∀ i, (d.job.layout.plan.template.equations (d.pos i)).aux = []) :
    total a z (fill d).layout.plan.template =
      lifts a z d + total a z d.job.layout.plan.template := by
  refine splice d.pos d.pos.injective (fun i => term a z i (WhirLiftTerminal.table d i).row.aux)
    (fun i => term a z i (d.job.layout.plan.template.equations i).aux)
    (fun i => term a z (d.pos i) (WhirLiftTerminal.row d i).row.aux) ?_ ?_ ?_
  · intro i
    rw [WhirLiftTerminal.table,d.pos.injective.extend_apply]
  · intro i
    rw [fresh,blankTerm]
  · intro i out
    rw [WhirLiftTerminal.table,Function.extend_apply' _ _ _ out]

theorem split (h : Hollow d)
    (fresh : ∀ i, (d.job.layout.plan.template.equations (d.pos i)).aux = []) :
    total a z (circuit (spec (built (fill d).layout))) =
      headerForm a z d.job.layout.plan + (terminals a z d.job.layout +
        (lifts a z d + total a z d.job.layout.plan.template)) := by
  rw [parts _ _ _ (clear d h),terminalTerms a z d h,liftTerms a z d fresh]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionAuxTerminal
