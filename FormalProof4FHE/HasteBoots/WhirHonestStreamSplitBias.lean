module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamSplitPool

@[expose] public section
/-! Charge only increases in the pooled selection probability on failing traces. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamSplitBias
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

open WhirHonestStreamSplitPool (possible group weight failures reference original)
open WhirHonestStreamSplitLaw (budget paths price)
open WhirHonestStreamSplitForce (partialTape)
open WhirSelectionBias (force force_measurable)
variable {X Y : Type} (keep : Input → Prop) (p : Program X) (ok : Trace → Prop)
    (q : X → Program Y) (bad : X → Set World)
    (stable : ∀ x w v, path (q x) w = path (q x) v → w ∈ bad x → v ∈ bad x)

def selects (r : Trace) (w : World) :=
  ok (path p w) ∧ r ∈ failures q bad (value p w)

theorem probability (impose : Trace → World → World) (r : Trace)
    (meas : Measurable (impose r)) :
    weight p ok q bad impose r = law {w | selects p ok q bad r (impose r w)} := by
  let e := fun l => impose r ⁻¹' cell l
  have sep : Set.PairwiseDisjoint ↑(group p ok q bad r) e := by
    intro l hl t ht ne
    have mem := fun u (h : u ∈ group p ok q bad r) =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
    exact Set.disjoint_left.mpr fun w a b => ne
      (((on_path p l (mem l hl) _).mp a).symm.trans ((on_path p t (mem t ht) _).mp b))
  have measurable (l : Trace) (_ : l ∈ group p ok q bad r) : MeasurableSet (e l) :=
    meas (assignment_measurable _ _)
  rw [weight,← measure_biUnion_finset (μ := law) sep measurable]
  congr 1
  ext w
  constructor
  · intro h
    obtain ⟨l,mem,hw⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨m,yes⟩ := Finset.mem_filter.mp mem
    obtain ⟨log,pass⟩ := Finset.mem_filter.mp m
    change selects p ok q bad r (impose r w)
    unfold selects value
    rw [(on_path p l log _).mp hw,fixed p l log _ hw]
    exact ⟨pass,yes⟩
  · rintro ⟨pass,h⟩
    refine Set.mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨member p (impose r w),pass⟩,?_⟩,
      (on_path p _ (member p _) _).mpr rfl⟩
    rw [WhirLifetimeSearch.value]
    exact h

def extra := ∑ r ∈ possible p ok q bad,
  (weight p ok q bad force r - weight p ok q bad (partialTape keep) r) * law (cell r)

include stable in
theorem bound :
    law {w | ok (path p w) ∧ w ∈ bad (value p w)} ≤
      budget keep p ok bad + extra keep p ok q bad := by
  rw [original p ok q bad stable,reference keep p ok q bad stable,extra,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← add_mul,add_comm]
  exact mul_le_mul_left le_tsub_add _

theorem neutral (h : ∀ r ∈ possible p ok q bad, ∀ w,
    selects p ok q bad r (force r w) → selects p ok q bad r (partialTape keep r w)) :
    extra keep p ok q bad = 0 := by
  refine Finset.sum_eq_zero fun r hr => ?_
  have meas : Measurable (partialTape keep r) := by
    apply measurable_pi_iff.mpr
    intro c
    by_cases a : keep (name c)
    · simpa only [partialTape,WhirHonestStreamSplitMass.mix,ite_eq_left a,Function.comp_def] using
        (measurable_pi_apply c).comp (force_measurable r)
    · simpa only [partialTape,WhirHonestStreamSplitMass.mix,ite_eq_right a] using
        (measurable_pi_apply c : Measurable (fun w : World => w c))
  rw [probability p ok q bad force r (force_measurable r),
    probability p ok q bad _ r meas]
  refine mul_eq_zero_of_left (tsub_eq_zero_of_le ?_) _
  exact measure_mono (fun w m => h r hr w m)

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamSplitBias
