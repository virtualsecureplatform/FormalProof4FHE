module
public import FormalProof4FHE.HasteBoots.WhirIndexMiner

@[expose] public section
/-! Isolate the response-law comparison for an arbitrary accepting oracle
program. The comparison uses every accepting log, without consulting the
predicate on its result. Hash and stream reads use the same coordinates. -/
namespace FormalProof4FHE.HasteBoots.WhirAcceptTransfer
open InputIndexedOracle NativeTranscript ObservationReplay MeasureTheory
open OracleProgram (run)
open WhirSharedMachine (shared view)
open WhirLogSelection (Trace)
open WhirPreludeCases (logs tape)
open WhirForkExecution (Check)
open WhirExtractionReplay (cell)
open WhirPacketMass (weight)
open WhirByteTransfer (edges loss)
open scoped Classical
noncomputable section

variable {A : Type} (p : Check A) (bad : A → Prop)

def event : Set World := {w | ∃ a, (run p (shared w)).run.1 = some a ∧ bad a}

def accepted := (logs p).image (List.map view)

def flagged := (accepted p).filter fun l => tape l ∈ event p bad

theorem project (l : Trace) : tape (l.map view) = tape l := by
  have eq : view ∘ view = view := by funext x; cases x <;> rfl
  rw [tape,List.map_map,eq]
  rfl

theorem replay (w : World) :
    (run p (shared (tape (run p (shared w)).run.2))).run = (run p (shared w)).run :=
  (OracleProgram.run_replay p).replay _ _ (WhirPreludeCases.truthful
    ((OracleProgram.run_replay p).truthful _))

theorem injective : Set.InjOn (List.map view) (↑(logs p) : Set Trace) := by
  intro x hx y hy eq
  have same : tape x = tape y := by rw [← project x,eq,project]
  have h := (Finset.mem_filter.mp (show x ∈ logs p from hx)).2.1
  rw [same] at h
  exact h.symm.trans (Finset.mem_filter.mp (show y ∈ logs p from hy)).2.1

theorem sep : Set.PairwiseDisjoint (↑(accepted p) : Set Trace) cell := by
  intro l hl r hr ne
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hr
  change Disjoint (cell (x.map view)) (cell (y.map view))
  rw [cell,cell,project,project]
  change Disjoint (WhirAuxFinish.cell x) (WhirAuxFinish.cell y)
  rw [WhirAuxFinish.cell_eq p x hx,WhirAuxFinish.cell_eq p y hy]
  exact Set.disjoint_left.mpr fun _ a b => ne (congrArg (List.map view) (a.symm.trans b))

theorem mass (μ : Measure World) :
    μ (event p bad) = ∑ l ∈ flagged p bad, μ (cell l) := by
  have det (w : World) : tape (run p (shared w)).run.2 ∈ event p bad ↔ w ∈ event p bad := by
    simp only [event,Set.mem_ofPred_eq,replay p w]
  have hit : ∀ w ∈ event p bad, (run p (shared w)).run.1 ≠ none := by
    rintro w ⟨a,h,_⟩
    rw [h]
    simp
  rw [WhirAuxFinish.sum_mass p μ _ det hit,flagged,accepted,Finset.filter_image,
    Finset.sum_image (fun _ hx _ hy eq => injective p (Finset.mem_filter.mp hx).1
      (Finset.mem_filter.mp hy).1 eq)]
  simp only [project,cell,WhirAuxFinish.cell]

theorem stream (e : WhirByteTransfer.Edge) (h : e ∈ edges (accepted p)) :
    ∃ x, e.1 = .inl x := by
  obtain ⟨l,m,t⟩ := Finset.mem_biUnion.mp h
  have mem : e.1 ∈ footprint l := by
    rw [← WhirByteTransfer.order_set]
    exact List.mem_toFinset.mpr (WhirByteTransfer.included _ _ _ t).1
  obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨o,ho,inc⟩ := Finset.mem_biUnion.mp mem
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ho)
  cases x with
  | start => simp [view,coordinates] at inc
  | output | hash =>
    obtain ⟨_,_,eq⟩ := Finset.mem_image.mp inc
    exact ⟨_,eq.symm⟩

def excess (μ : Measure World) (ρ : ENNReal) :=
  ∑ l ∈ accepted p, (μ (cell l) - ρ * weight l)

theorem transfer (μ : Measure World) (ρ cap : ENNReal) (ideal : law (event p bad) ≤ cap) :
    μ (event p bad) ≤ ρ * cap + excess p μ ρ := by
  rw [mass p bad] at ideal ⊢
  have wt (l : Trace) : law (cell l) = weight l := assignment_mass _ _
  simp only [wt] at ideal
  refine le_trans ?_ (add_le_add (mul_le_mul_right ideal ρ)
    (Finset.sum_le_sum_of_subset (show flagged p bad ⊆ accepted p from Finset.filter_subset _ _)
      (f := fun l => μ (cell l) - ρ * weight l)))
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => by rw [add_comm]; exact le_tsub_add

theorem bytes (μ : Measure World) [IsProbabilityMeasure μ] (cap : ENNReal)
    (ideal : law (event p bad) ≤ cap) :
    μ (event p bad) ≤ cap + loss μ (accepted p) cap := by
  rw [mass p bad] at ideal ⊢
  have wt (l : Trace) : law (cell l) = weight l := assignment_mass _ _
  simp only [wt] at ideal
  have sub : flagged p bad ⊆ accepted p := Finset.filter_subset _ _
  exact WhirByteTransfer.sum_bound _ μ (fun _ h _ g => sep p (sub h) (sub g)) _ sub cap ideal

theorem dominated (μ : Measure World) (ρ cap : ENNReal) (ideal : law (event p bad) ≤ cap)
    (upper : ∀ l ∈ accepted p, μ (cell l) ≤ ρ * weight l) :
    μ (event p bad) ≤ ρ * cap := by
  have zero : excess p μ ρ = 0 :=
    Finset.sum_eq_zero fun l h => tsub_eq_zero_of_le (upper l h)
  simpa only [zero,add_zero] using transfer p bad μ ρ cap ideal

end
end FormalProof4FHE.HasteBoots.WhirAcceptTransfer
