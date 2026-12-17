module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamChoiceBudget
import all FormalProof4FHE.HasteBoots.WhirHonestStreamExposure

@[expose] public section
/-! Maximize the conditional probability of false acceptance over every reachable request. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamChoiceBest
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

def candidates := (logs (record p)).image (chosen p)

theorem reachable (w : World) : value p w ∈ candidates p :=
  Finset.mem_image.mpr ⟨_,member p w,WhirLifetimeSearch.value p w⟩

def posterior (l : Trace) (r : Request) := risk (seen l) (tape l) r

theorem optimum (l : Trace) : ∃ z ∈ candidates p, ∀ x ∈ candidates p,
    posterior l (route x) ≤ posterior l (route z) :=
  Finset.exists_max_image (candidates p) (fun x => posterior l (route x))
    ⟨_,reachable p (fun _ => 0)⟩

def best (l : Trace) := Classical.choose (optimum p route l)

theorem bestMem (l : Trace) : best p route l ∈ candidates p :=
  (Classical.choose_spec (optimum p route l)).1

theorem maximizes (l : Trace) (x : X) (m : x ∈ candidates p) :
    law (cell l ∩ falseClaim (route x)) ≤ law (cell l ∩ falseClaim (route (best p route l))) := by
  have h := (Classical.choose_spec (optimum p route l)).2 x m
  unfold cell
  rw [exactRisk,exactRisk]
  exact mul_le_mul_right h _

def select (i : ℕ) (g : Trace → X) := monitor (take i p) fun l _ => g l

theorem prefixPath (i : ℕ) (w : World) : path (take i p) w = (path p w).take i := by
  unfold path
  rw [NativeProgramPrefix.take_run]
  exact (WhirPrefixCongruence.prefix_data p (shared w) i).1

theorem runSelect (i : ℕ) (g : Trace → X) (w : World) :
    value (select p i g) w = g (path (take i p) w) ∧ cost (select p i g) w ≤ i := by
  unfold select value cost
  rw [monitored]
  refine ⟨rfl,?_⟩
  change (path (take i p) w).length ≤ i
  rw [prefixPath,List.length_take]
  exact min_le_left _ _

def winning (i : ℕ) (g : Trace → X) : Set World :=
  {w | w ∈ falseClaim (route (g (path (take i p) w)))}

theorem attained (i : ℕ) (g : Trace → X) :
    winning p route i g = {w | cost (select p i g) w ≤ i ∧ w ∈ forged (select p i g) route} := by
  ext w
  simp only [winning,Set.mem_ofPred_eq,forged,falseClaim,result,Function.comp_apply,
    (runSelect p i g w).1,(runSelect p i g w).2,true_and]

def level (i : ℕ) := law (winning p route i (best p route))

theorem optimal (i : ℕ) (g : Trace → X) (h : ∀ l, g l ∈ candidates p) :
    law (winning p route i g) ≤ level p route i := by
  have eq (l : Trace) (m : l ∈ logs (record (take i p))) (f : Trace → X) :
      cell l ∩ winning p route i f = cell l ∩ falseClaim (route (f l)) := by
    ext w
    apply and_congr_right
    intro hw
    change w ∈ falseClaim (route (f (path (take i p) w))) ↔ _
    rw [(on_path _ _ m w).mp hw]
  rw [level,WhirHonestStreamExposure.part (take i p),
    WhirHonestStreamExposure.part (take i p) (winning p route i (best p route))]
  refine Finset.sum_le_sum fun l m => ?_
  rw [eq l m,eq l m]
  exact maximizes p route l _ (h l)

theorem monotone : Monotone (level p route) := by
  intro i j le
  refine (measure_mono ?_).trans (optimal p route j (fun l => best p route (l.take i))
    (fun _ => bestMem p route _))
  intro w h
  change w ∈ falseClaim (route (best p route ((path (take j p) w).take i)))
  rw [prefixPath,List.take_take,min_eq_left le,← prefixPath]
  exact h

theorem covers (i : ℕ) :
    law {w | cost p w ≤ i ∧ w ∈ forged p route} ≤ level p route i := by
  let f := fun l => if chosen p l ∈ candidates p then chosen p l else best p route l
  have hf (l : Trace) : f l ∈ candidates p := by
    unfold f
    split
    · assumption
    · exact bestMem p route l
  refine (measure_mono ?_).trans (optimal p route i f hf)
  rintro w ⟨le,no,hit⟩
  rw [result] at hit
  change w ∈ falseClaim (route (f (path (take i p) w)))
  rw [prefixPath,List.take_of_length_le (show (path p w).length ≤ i from le)]
  unfold f
  rw [WhirLifetimeSearch.value,ite_eq_left (show (run p (shared w)).run.1 ∈ candidates p from reachable p w)]
  exact ⟨no,hit⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamChoiceBest
