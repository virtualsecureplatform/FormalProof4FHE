module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamChoiceBest

@[expose] public section
/-! Average over actual prefixes and retain the probability of rare histories. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamChoiceValue
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open WhirHonestAdaptivePlan (value cost result)
open WhirGroundQueries (answer)
open WhirLifetimeSearch (path member on_path)
open WhirLogSelection (Trace seen record chosen fixed)
open WhirAuxFinish (cell)
open WhirPreludeCases (logs tape)
open WhirHonestStreamDomain (name)
open WhirSharedMachine (shared)
open scoped Classical
noncomputable section

open WhirHonestStreamSplitRequest (check falseClaim forged allPaths)
open WhirHonestStreamSplitPool (failures possible weight)
open WhirHonestStreamDesign (Request audit)
open WhirHonestStreamSplitBias (selects probability)
open WhirSelectionBias (force force_measurable)

open WhirHonestStreamContactBase (fixedRisk)

open WhirHonestStreamChoiceStep (Reply History fiber payoff Step Local partition total)

open WhirHonestStreamChoiceMass (positions support response combine score risk exactRisk unchanged)
open WhirHonestStreamContactBase (losing)

open NativeProgramPrefix (take)
open WhirLookupRegistration (monitor monitored)

variable {X : Type} (p : Program X) (route : X → Request)

open WhirHonestStreamChoiceBest (level best winning select posterior prefixPath)

theorem baseline : level p route 0 ≤ 1 / 2^81 := by
  refine (measure_mono ?_).trans (fixedRisk (route (best p route [])))
  intro w h
  change w ∈ falseClaim (route (best p route (path (take 0 p) w))) at h
  rw [prefixPath,List.take_zero] at h
  exact h

def gain (i : ℕ) := level p route (i+1) - level p route i

theorem account (q : ℕ) :
    level p route q = level p route 0 + ∑ i ∈ Finset.range q, gain p route i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ,← add_assoc,← ih,gain,add_tsub_cancel_of_le
      (WhirHonestStreamChoiceBest.monotone p route (Nat.le_succ q))]

theorem risk (q : ℕ) :
    law {w | cost p w ≤ q ∧ w ∈ forged p route} ≤
      1 / 2^81 + ∑ i ∈ Finset.range q, gain p route i := by
  refine (WhirHonestStreamChoiceBest.covers p route q).trans ?_
  rw [account]
  exact add_le_add (baseline p route) le_rfl

theorem eighty (cap : ∑ i ∈ Finset.range (2^42), gain p route i ≤ 1 / 2^81) :
    law {w | cost p w ≤ 2^42 ∧ w ∈ forged p route} ≤ 1 / 2^80 := by
  refine (risk p route _).trans ((add_le_add le_rfl cap).trans ?_)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat]
  norm_num

theorem criterion (q : ℕ) (b : ENNReal) :
    (∀ (r : Program X) (g : X → Request),
      law {w | cost r w ≤ q ∧ w ∈ forged r g} ≤ b) ↔
    ∀ (r : Program X) (g : X → Request),
      level r g 0 + ∑ i ∈ Finset.range q, gain r g i ≤ b := by
  constructor
  · intro h r g
    rw [← account]
    unfold level
    rw [WhirHonestStreamChoiceBest.attained]
    exact h _ _
  · intro h r g
    exact (WhirHonestStreamChoiceBest.covers r g q).trans
      ((account r g q).le.trans (h r g))

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamChoiceValue
