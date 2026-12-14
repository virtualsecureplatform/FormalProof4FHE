module
public import FormalProof4FHE.HasteBoots.WhirLiftTerminal
public import FormalProof4FHE.HasteBoots.WhirLedgerPads

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirStageLedger
open WhirLiftTerminal (Stage fill table)
open WhirTerminalCircuit (built beginAt)
open WhirAuxBuilder (patchedRow)
open WhirGkrCircuit (full spec)
open WhirMultiplicity (circuit equations)
open WhirLookupLayout (slots)
open WhirLookupRegistration (Setup)
open WhirLedgerPads (register encode)
open WhirOtp (Memory residual recorded)
noncomputable section

variable {br ks : Setup} {n m k : ℕ} (d : Stage br ks n m k) (i : Fin n)

/-- A ledger slot can be interleaved with the Lift rows in either branch. -/
def Gap :=
  let p := d.job.layout.plan
  (p.left.stage.mult.val < i.val ∧ i.val < p.right.stage.loc.eqBase) ∨
  p.right.stage.mult.val < i.val

theorem free (gap : Gap d i) : ¬ ∃ j, (full (built (fill d).layout)).pos j = i := by
  have h := gap
  unfold Gap at h
  have lm := d.job.layout.plan.left.equations
  have rm := d.job.layout.plan.right.equations
  have ord := d.job.layout.plan.equations
  rintro ⟨(⟨r,j⟩|⟨r,j⟩)|(⟨r,j⟩|⟨r,j⟩),eq⟩
  all_goals
    have e := congrArg Fin.val eq
    have hr := r.isLt
    have hj := j.isLt
  · change d.job.layout.plan.left.stage.loc.eqBase + 3*r.val + j.val = i.val at e
    omega
  · change d.job.layout.plan.right.stage.loc.eqBase + 3*r.val + j.val = i.val at e
    omega
  · change d.job.layout.plan.left.stage.loc.eqBase + 3*slots br.keys + 2*r.val + j.val = i.val at e
    omega
  · change d.job.layout.plan.right.stage.loc.eqBase + 3*slots ks.keys + 2*r.val + j.val = i.val at e
    omega

theorem free_terminal (gap : Gap d i) : ¬ ∃ j, WhirTerminalCircuit.location (fill d).layout j = i := by
  rintro ⟨j,eq⟩
  have h := gap
  unfold Gap at h
  have ord := d.job.layout.plan.equations
  have range := WhirTerminalCircuit.bounds d.job.layout j
  change WhirTerminalCircuit.location d.job.layout j = _ at eq
  dsimp only [beginAt] at range
  rw [eq] at range
  have rm := d.job.layout.plan.right.equations
  omega

theorem installed (gap : Gap d i) (fresh : ¬ ∃ j, d.pos j = i) :
    (circuit (spec (built (fill d).layout))).equations i = d.job.layout.plan.template.equations i := by
  have h := gap
  unfold Gap at h
  have ord := d.job.layout.plan.equations
  have rm := d.job.layout.plan.right.equations
  let p := built (fill d).layout
  have ne1 : i ≠ (spec p).brIndex := by
    change i ≠ d.job.layout.plan.left.stage.mult
    omega
  have ne2 : i ≠ (spec p).ksIndex := by
    change i ≠ d.job.layout.plan.right.stage.mult
    omega
  change equations (spec p) _ = _
  rw [equations,ite_eq_right ne1,ite_eq_right ne2]
  change (patchedRow (full p) (WhirTopCircuit.base (WhirGkrCircuit.design p)) _).row = _
  rw [patchedRow,Function.extend_apply' _ _ _ (free d i gap)]
  change (WhirTerminalCircuit.table (fill d).layout i).row = _
  rw [WhirTerminalCircuit.table,Function.extend_apply' _ _ _ (free_terminal d i gap)]
  change (table d i).row = _
  rw [table,Function.extend_apply' _ _ _ fresh]

def InLedger (ts : WhirOtp.Terms) (rhs : WhirGoldFour.K) :=
  ∃ j, Gap d j ∧ (¬ ∃ t, d.pos t = j) ∧
    d.job.layout.plan.template.equations j = register (encode ts rhs)

theorem discharged {a g : Memory} {ts : WhirOtp.Terms} {rhs : WhirGoldFour.K}
    (zero : ∀ j, ((circuit (spec (built (fill d).layout))).equations j).value a g = 0)
    (entry : InLedger d ts rhs) : residual a ts rhs = 0 := by
  obtain ⟨j,gap,fresh,eq⟩ := entry
  have h := zero j
  rw [installed d j gap fresh,eq] at h
  exact (recorded _ _ _).mpr ((WhirLedgerPads.registered a g _ _).mp h)

end
end FormalProof4FHE.HasteBoots.WhirStageLedger
