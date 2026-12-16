module
public import FormalProof4FHE.HasteBoots.WhirHonestWideReports
public import FormalProof4FHE.HasteBoots.WhirHonestGateVerifier

@[expose] public section
/-! Use the existing capacity check with the original verifier and unrestricted collection. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWideGate
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirHonestGateTable (Checked inputs)
open WhirHonestGateVerifier (falseClaim issued)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestAdaptivePlan (value)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
noncomputable section

variable (s : Checked) {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields s.design.c.index s.design.c.k)

def outer := WhirHonestGateVerifier.guard s.ready fun h =>
  let i := inputs s h
  WhirHonestQueryRule.verifier (fixed i) (plans i) (space i) aux l fields

theorem original (h : s.ready = true) :
    let i := inputs s h
    outer s aux l fields =
      WhirHonestQueryRule.verifier (fixed i) (plans i) (space i) aux l fields := by
  unfold outer WhirHonestGateVerifier.guard
  rw [dite_eq_left h]

theorem rejected (h : s.ready ≠ true) : outer s aux l fields = .pure none := by
  unfold outer WhirHonestGateVerifier.guard
  rw [dite_eq_right h]

theorem output :
    law {w | falseClaim s ∧ value (outer s aux l fields) w ≠ none} ≤ 1 / 2^79 := by
  by_cases h : s.ready = true
  · rw [original s aux l fields h]
    let i := inputs s h
    exact WhirHonestWideOutput.output (fixed i) (plans i) (space i) aux l fields
  · rw [rejected s aux l fields h]
    refine (measure_mono (t := ∅) ?_).trans (measure_empty.le.trans bot_le)
    exact fun w bad => (bad.2 rfl).elim

theorem reports (cap : s.design.c.budget ≤ 13031248791810) :
    law {w | value (outer s aux l fields) w ≠ none ∧ ¬ issued s aux l fields w} ≤ 1 / 2^80 := by
  by_cases h : s.ready = true
  · rw [original s aux l fields h]
    let i := inputs s h
    refine (measure_mono ?_).trans
      (WhirHonestWideReports.reports (fixed i) (plans i) (space i) aux l fields cap)
    exact fun w bad => ⟨bad.1,fun ok => bad.2 ⟨h,ok⟩⟩
  · rw [rejected s aux l fields h]
    refine (measure_mono (t := ∅) ?_).trans (measure_empty.le.trans bot_le)
    exact fun w bad => (bad.1 rfl).elim

end
end FormalProof4FHE.HasteBoots.WhirHonestWideGate
