module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamContactCharge

@[expose] public section
/-! Compare choosing a checked request before or after a single oracle response. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamChoiceStep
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

abbrev Reply (n : ℕ) := Fin n → Byte

def fiber (x : Input) (off n : ℕ) (y : Reply n) : Set World :=
  {w | block w x off n = y}

/-- A prefix fixes all earlier replies, including repeated or overlapping reads. -/
inductive History : ℕ → Set World → Prop
  | init : History 0 Set.univ
  | next {j : ℕ} {e : Set World} (prior : History j e)
      (x : Input) (off n : ℕ) (y : Reply n) : History (j+1) (e ∩ fiber x off n y)

variable (e : Set World) (x : Input) (off n : ℕ)

theorem partition (s : Reply n → Set World) :
    law (e ∩ {w | w ∈ s (block w x off n)}) =
      ∑ y : Reply n, law ((e ∩ fiber x off n y) ∩ s y) := by
  let a := e ∩ {w | w ∈ s (block w x off n)}
  let μ := law.restrict a
  have meas (y : Reply n) : MeasurableSet (fiber x off n y) :=
    (block_measurable x off n) (measurableSet_singleton y)
  have sep : Set.PairwiseDisjoint ↑(Finset.univ : Finset (Reply n)) (fiber x off n) := by
    intro y _ z _ ne
    exact Set.disjoint_left.mpr fun _ h k => ne (Eq.trans (Eq.symm h) k)
  have cover : (⋃ y ∈ (Finset.univ : Finset (Reply n)), fiber x off n y) = Set.univ :=
    Set.eq_univ_of_forall fun w => Set.mem_iUnion₂.mpr ⟨_,Finset.mem_univ _,rfl⟩
  have eq := measure_biUnion_finset (μ := μ) sep (fun y _ => meas y)
  rw [cover,Measure.restrict_apply_univ] at eq
  refine eq.trans (Finset.sum_congr rfl fun y _ => ?_)
  rw [Measure.restrict_apply (meas y)]
  congr 1
  ext w
  change (block w x off n = y ∧ w ∈ e ∧ w ∈ s (block w x off n)) ↔
    (w ∈ e ∧ block w x off n = y) ∧ w ∈ s y
  exact ⟨fun ⟨h,m,v⟩ => ⟨⟨m,h⟩,h ▸ v⟩,fun ⟨⟨m,h⟩,v⟩ => ⟨h,m,h.symm ▸ v⟩⟩

theorem total : ∑ y : Reply n, law (e ∩ fiber x off n y) = law e := by
  simpa only [Set.inter_univ,Set.mem_univ,Set.ofPred_true] using
    (partition e x off n (fun _ => Set.univ)).symm

def payoff (choose : Reply n → Request) :=
  law (e ∩ {w | w ∈ falseClaim (choose (block w x off n))})

def Step (rate : ENNReal) := ∀ choose : Reply n → Request, ∃ y,
  payoff e x off n choose ≤ law (e ∩ falseClaim (choose y)) + rate * law e

def Local (q : ℕ) (rate : ENNReal) := ∀ j < q, ∀ a, History j a →
  ∀ key pos count, Step a key pos count rate

theorem known (y : Reply n) (h : e ⊆ fiber x off n y) (rate : ENNReal) :
    Step e x off n rate := by
  intro choose
  refine ⟨y,le_trans (measure_mono ?_) le_self_add⟩
  rintro w ⟨m,hit⟩
  have eq : block w x off n = y := h m
  exact ⟨m,eq ▸ (show w ∈ falseClaim (choose (block w x off n)) from hit)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamChoiceStep
