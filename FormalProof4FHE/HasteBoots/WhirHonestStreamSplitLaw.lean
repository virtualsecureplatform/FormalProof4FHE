module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamSplitMass

@[expose] public section
/-! Average the separated experiment over reference tapes without a union bound over proof choices. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamSplitLaw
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

open WhirHonestStreamSplitMass (mix masked visible consistent)
variable {X : Type} (keep : Input → Prop) (p : Program X) (ok : Trace → Prop)
    (bad : X → Set World)

def paths := (logs (record p)).filter ok

def event (ref : World) : Set World := {w |
  ok (path p (mix keep ref w)) ∧ w ∈ bad (value p (mix keep ref w))}

def price (l : Trace) := law (visible keep l ∩ bad (chosen p l))

def debit (l : Trace) := (masked keep l).indicator (fun _ => price keep p bad l)

theorem branch (l : Trace) (m : l ∈ paths p ok) (ref : World) :
    debit keep p bad l ref =
      (law.restrict (event keep p ok bad ref)) (mix keep ref ⁻¹' cell l) := by
  obtain ⟨mem,yes⟩ := Finset.mem_filter.mp m
  by_cases h : ref ∈ masked keep l
  · have eq : mix keep ref ⁻¹' cell l = visible keep l := by
      ext w
      exact (consistent keep l ref w).trans (and_iff_right h)
    rw [debit,Set.indicator_of_mem h,eq,Measure.restrict_apply
      (show MeasurableSet (visible keep l) from assignment_measurable _ _)]
    unfold price
    congr 1
    ext w
    by_cases hw : w ∈ visible keep l
    · have s := (consistent keep l ref w).mpr ⟨h,hw⟩
      have v : value p (mix keep ref w) = chosen p l := fixed p l mem _ s
      simp only [Set.mem_inter_iff,event,Set.mem_ofPred_eq,(on_path p l mem _).mp s,v,yes,true_and]
    · simp [hw]
  · have eq : mix keep ref ⁻¹' cell l = ∅ := by
      ext w
      simp only [Set.mem_preimage,consistent,h,false_and,Set.notMem_empty]
    rw [debit,Set.indicator_of_notMem h,eq,measure_empty]

theorem sum (ref : World) :
    ∑ l ∈ paths p ok, debit keep p bad l ref ≤ law (event keep p ok bad ref) := by
  let μ := law.restrict (event keep p ok bad ref)
  let f := fun l => mix keep ref ⁻¹' cell l
  have sep : Set.PairwiseDisjoint ↑(paths p ok) f := by
    intro l hl r hr ne
    exact Set.disjoint_left.mpr fun w a b => ne
      (((on_path p l (Finset.mem_filter.mp hl).1 _).mp a).symm.trans
        ((on_path p r (Finset.mem_filter.mp hr).1 _).mp b))
  have meas (l : Trace) (_ : l ∈ paths p ok) : MeasurableSet (f l) := by
    have eq : f l = if ref ∈ masked keep l then visible keep l else ∅ := by
      ext w
      by_cases h : ref ∈ masked keep l <;> simp [f,consistent,h]
    rw [eq]
    split
    · exact assignment_measurable _ _
    · exact MeasurableSet.empty
  rw [Finset.sum_congr rfl (fun l hl => branch keep p ok bad l hl ref),
    ← measure_biUnion_finset (μ := μ) sep meas]
  exact (measure_mono (Set.subset_univ _)).trans (Measure.restrict_apply_univ _).le

def budget := ∑ l ∈ paths p ok, law (masked keep l) * price keep p bad l

theorem average (b : ENNReal) (h : ∀ ref, law (event keep p ok bad ref) ≤ b) :
    budget keep p ok bad ≤ b := by
  have le : (∫⁻ ref, ∑ l ∈ paths p ok, debit keep p bad l ref ∂law) ≤ ∫⁻ _ : World, b ∂law :=
    lintegral_mono fun ref => (sum keep p ok bad ref).trans (h ref)
  rw [lintegral_finsetSum (f := debit keep p bad) _ (fun _ _ =>
    measurable_const.indicator (assignment_measurable _ _)),lintegral_const,measure_univ,mul_one] at le
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) le
  intro l _
  rw [debit,lintegral_indicator_const (show MeasurableSet (masked keep l) from assignment_measurable _ _),
    mul_comm]

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamSplitLaw
