module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamContactBase

@[expose] public section
/-! Evaluate selection by replaying each failing audit on one common preparation tape. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamContactLaw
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

open WhirHonestStreamContactBase (mass losing reserve mono)
variable {X : Type} (p : Program X) (route : X → Request)

def pool := possible p allPaths (check ∘ route) (falseClaim ∘ route)

def active (t : Trace) (w : World) := t ∈ losing (route (value p (force t w)))

def replayed (w : World) := (pool p route).filter (fun t => active p route t w)

theorem measurable (t : Trace) : MeasurableSet {w | active p route t w} := by
  let s := (logs (record p)).filter fun l => t ∈ losing (route (chosen p l))
  have eq : {w | active p route t w} = force t ⁻¹' (⋃ l ∈ s, cell l) := by
    ext w
    constructor
    · intro h
      refine Set.mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr ⟨member p (force t w),?_⟩,
        (on_path _ _ (member p _) _).mpr rfl⟩
      rw [WhirLifetimeSearch.value]
      exact h
    · intro h
      obtain ⟨l,m,yes⟩ := Set.mem_iUnion₂.mp h
      obtain ⟨log,hit⟩ := Finset.mem_filter.mp m
      change t ∈ losing (route (run p (shared (force t w))).run.1)
      rw [fixed p l log _ yes]
      exact hit
  rw [eq]
  exact (force_measurable t) (s.finite_toSet.measurableSet_biUnion
    (fun _ _ => assignment_measurable _ _))

theorem exactRisk : law (forged p route) = ∫⁻ w, mass (replayed p route w) ∂law := by
  let f := fun t => {w | active p route t w}.indicator (fun _ => law (cell t))
  have eq (w : World) : mass (replayed p route w) = ∑ t ∈ pool p route, f t w := by
    simp only [mass,replayed,Finset.sum_filter,f,Set.indicator,Set.mem_ofPred_eq]
  rw [WhirHonestStreamSplitRequest.exactRisk,funext eq,
    lintegral_finsetSum (f := f) _ (fun t _ => measurable_const.indicator (measurable p route t))]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold f
  rw [lintegral_indicator_const (measurable p route t),mul_comm,
    probability p _ _ _ force t (force_measurable t)]
  simp only [selects,allPaths,true_and,active,losing,failures,Function.comp_apply]

def gain (w : World) := replayed p route w \ losing (route (value p w))

theorem residual :
    law (forged p route) ≤ 1 / 2^81 + ∫⁻ w, mass (gain p route w) ∂law := by
  rw [exactRisk]
  calc
    _ ≤ ∫⁻ w, 1 / 2^81 + mass (gain p route w) ∂law := by
      apply lintegral_mono
      intro w
      let a := losing (route (value p w))
      have sub : replayed p route w ⊆ a ∪ gain p route w := by
        intro t ht
        by_cases h : t ∈ a
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ht,h⟩)
      refine (WhirHonestStreamContactBase.mono sub).trans ?_
      unfold mass
      rw [Finset.sum_union (show Disjoint a (gain p route w) from Finset.disjoint_sdiff)]
      exact add_le_add (reserve _) le_rfl
    _ = _ := by rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamContactLaw
