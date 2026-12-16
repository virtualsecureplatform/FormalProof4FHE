module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamInstalled

@[expose] public section
/-! Apply stream replay to both checked selection experiments and their union. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamSelection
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

open WhirHonestLogCount (count width scaled)
open WhirHonestQueryRisk (logs)
open WhirHonestSelectedVerifier (wrong exact_risk)

theorem integer (pick : Program Fixed) (a bits : ℕ) :
    law (wrong pick) ≤ (a : ENNReal) / 2^bits ↔
      count (logs pick) * 2^bits ≤ a * 256 ^ width (logs pick) := by
  rw [exact_risk]
  unfold logs
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)),
    ← ENNReal.mul_le_mul_iff_left (by positivity : (256 : ENNReal) ^ width
      (WhirAcceptTransfer.flagged (audit pick) incorrect) ≠ 0)
      (by finiteness),mul_right_comm,scaled]
  norm_cast

section
open NativeRootMessage (Digest)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)

variable (u : Fixed) (recipes : Digest → InputPlan u) (placement : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

theorem packageRisk :
    law (wrong (WhirHonestWindowCalls.pick u recipes placement aux l fields)) ≤ 5 / 2^83 := by
  rw [WhirHonestWindowCalls.same]
  exact WhirHonestStreamInstalled.output u recipes placement aux l fields

theorem selectorRisk :
    law (wrong (WhirHonestQuerySelector.program aux l u recipes placement fields)) ≤ 5 / 2^83 := by
  rw [← WhirHonestRuleRisk.same]
  exact WhirHonestStreamClaims.output u recipes placement aux l fields

end

variable (s : Checked) {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields s.design.c.index s.design.c.k)

open WhirHonestWideSelection (installed selector)
private theorem checked (f : s.ready = true → Program (Option Fixed))
    (ok : ∀ h, law (event (f h) incorrect) ≤ 5 / 2^83) :
    law (event (WhirHonestGateVerifier.guard s.ready f) incorrect) ≤ 5 / 2^83 := by
  unfold WhirHonestGateVerifier.guard
  split
  · exact ok _
  · refine (measure_mono (t := ∅) ?_).trans (measure_empty.le.trans bot_le)
    rintro w ⟨a,ha,_⟩
    exact False.elim ((Option.some_ne_none a) (show (none : Option Fixed) = some a from ha).symm)

theorem installedOutput : law (event (installed s aux l fields) incorrect) ≤ 5 / 2^83 := by
  apply checked
  intro h
  let i := inputs s h
  rw [← wrong_eq]
  exact packageRisk (fixed i) (plans i) (space i) aux l fields

theorem selectorOutput : law (event (selector s aux l fields) incorrect) ≤ 5 / 2^83 := by
  apply checked
  intro h
  let i := inputs s h
  rw [← wrong_eq]
  exact selectorRisk (fixed i) (plans i) (space i) aux l fields

theorem either :
    law (event (installed s aux l fields) incorrect ∪ event (selector s aux l fields) incorrect) ≤
      5 / 2^82 := by
  refine (measure_union_le _ _).trans ((add_le_add (installedOutput s aux l fields)
    (selectorOutput s aux l fields)).trans ?_)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamSelection
