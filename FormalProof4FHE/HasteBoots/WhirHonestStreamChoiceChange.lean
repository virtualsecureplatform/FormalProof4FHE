module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamChoiceValue
import all FormalProof4FHE.HasteBoots.WhirHonestStreamExposure

@[expose] public section
/-! Measure the benefit of changing the chosen request at each realized prefix. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamChoiceChange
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

open WhirHonestStreamChoiceBest (level best winning select posterior prefixPath bestMem maximizes)
open WhirHonestStreamChoiceValue (gain)
open WhirHonestStreamExposure (part)

def mass (l : Trace) (x : X) := law (cell l ∩ falseClaim (route x))

def changeAt (i : ℕ) (l : Trace) :=
  mass route l (best p route l) - mass route l (best p route (l.take i))

theorem joint (l : Trace) (x : X) :
    mass route l x = law (cell l) * posterior l (route x) :=
  exactRisk (seen l) (tape l) (route x)

theorem changeFormula (i : ℕ) (l : Trace) :
    changeAt p route i l = law (cell l) *
      (posterior l (route (best p route l)) - posterior l (route (best p route (l.take i)))) := by
  rw [changeAt,joint,joint,ENNReal.mul_sub (fun _ _ => measure_ne_top law (cell l))]

theorem expand (i : ℕ) (g : Trace → X) :
    law (winning p route i g) = ∑ l ∈ logs (record (take i p)), mass route l (g l) := by
  rw [part (take i p)]
  refine Finset.sum_congr rfl fun l m => ?_
  unfold mass
  congr 1
  ext w
  apply and_congr_right
  intro h
  change w ∈ falseClaim (route (g (path (take i p) w))) ↔ _
  rw [(on_path _ _ m w).mp h]

theorem previous (i : ℕ) :
    level p route i = ∑ l ∈ logs (record (take (i+1) p)), mass route l (best p route (l.take i)) := by
  rw [← expand p route (i+1) (fun l => best p route (l.take i))]
  unfold level
  congr 1
  ext w
  simp only [winning,Set.mem_ofPred_eq,prefixPath,List.take_take,min_eq_left (Nat.le_succ i)]

theorem ledger (i : ℕ) :
    gain p route i = ∑ l ∈ logs (record (take (i+1) p)), changeAt p route i l := by
  have eq : level p route (i+1) =
      (∑ l ∈ logs (record (take (i+1) p)), changeAt p route i l) + level p route i := by
    rw [previous p route i,← Finset.sum_add_distrib,level,expand]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [changeAt,tsub_add_cancel_of_le (show mass route l (best p route (l.take i)) ≤
      mass route l (best p route l) from maximizes p route l _ (bestMem p route _))]
  rw [gain,eq,ENNReal.add_sub_cancel_right (show level p route i ≠ ⊤ from measure_ne_top _ _)]

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamChoiceChange
