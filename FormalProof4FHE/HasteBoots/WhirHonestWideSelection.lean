module
public import FormalProof4FHE.HasteBoots.WhirHonestWideInstalled

@[expose] public section
/-! Check placement before either unrestricted selection experiment. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWideSelection
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirHonestGateTable (Checked inputs)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestSelectedVerifier (audit incorrect wrong_eq)
open WhirAcceptTransfer (event)
open WhirFixedAssignment (Fixed)
open OracleProgram (Program)
noncomputable section

variable (s : Checked) {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields s.design.c.index s.design.c.k)

def installed := WhirHonestGateVerifier.guard s.ready fun h =>
  let i := inputs s h
  audit (WhirHonestWindowCalls.pick (fixed i) (plans i) (space i) aux l fields)

def selector := WhirHonestGateVerifier.guard s.ready fun h =>
  let i := inputs s h
  audit (WhirHonestQuerySelector.program aux l (fixed i) (plans i) (space i) fields)

private theorem checked (f : s.ready = true → Program (Option Fixed))
    (ok : ∀ h, law (event (f h) incorrect) ≤ 1 / 2^79) :
    law (event (WhirHonestGateVerifier.guard s.ready f) incorrect) ≤ 1 / 2^79 := by
  unfold WhirHonestGateVerifier.guard
  split
  · exact ok _
  · refine (measure_mono (t := ∅) ?_).trans (measure_empty.le.trans bot_le)
    rintro w ⟨a,ha,_⟩
    exact False.elim ((Option.some_ne_none a) (show (none : Option Fixed) = some a from ha).symm)

theorem installedOutput : law (event (installed s aux l fields) incorrect) ≤ 1 / 2^79 := by
  apply checked
  intro h
  let i := inputs s h
  exact WhirHonestWideInstalled.auditOutput (fixed i) (plans i) (space i) aux l fields

theorem selectorOutput : law (event (selector s aux l fields) incorrect) ≤ 1 / 2^79 := by
  apply checked
  intro h
  let i := inputs s h
  rw [← wrong_eq]
  exact WhirHonestWideReports.selector (fixed i) (plans i) (space i) aux l fields

end
end FormalProof4FHE.HasteBoots.WhirHonestWideSelection
