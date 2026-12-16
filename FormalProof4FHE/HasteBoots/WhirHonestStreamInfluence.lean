module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamSeparated

@[expose] public section
/-! Measure selection bias on accepting transcripts of each reachable checked audit. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamInfluence
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open WhirSharedMachine (shared)
open WhirLogSelection (Trace record chosen fixed partition)
open WhirPreludeCases (logs tape)
open WhirLifetimeSearch (path member on_path)
open WhirAuxFinish (cell)
open WhirSelectionBias (force force_measurable pair)
open WhirHonestStreamDesign (Request audit)
open WhirHonestAdaptivePlan (value)
open WhirFixedAssignment (Fixed)
open scoped Classical
noncomputable section

abbrev Audit := Program (Option Fixed)

variable {X : Type} (p : Program X) (route : X → Request)

def select (w : World) := audit (route (value p w))

def choices := (logs (record p)).image fun l => audit (route (chosen p l))

theorem reachable (w : World) : select p route w ∈ choices p route :=
  Finset.mem_image.mpr ⟨_,member p w,congrArg (fun x => audit (route x))
    (WhirLifetimeSearch.value p w)⟩

variable (q : Audit)

def leads : Set World := {w | select p route w = q}

def paths := (logs (record p)).filter fun l => audit (route (chosen p l)) = q

private theorem cover : leads p route q = ⋃ l ∈ paths p route q, cell l := by
  ext w
  constructor
  · intro h
    have mem := member p w
    refine Set.mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr ⟨mem,?_⟩,(on_path _ _ mem w).mpr rfl⟩
    rw [WhirLifetimeSearch.value]
    exact h
  · intro h
    obtain ⟨l,hl,hw⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hl
    change audit (route (run p (shared w)).run.1) = q
    rw [fixed p l mem w hw,eq]

private theorem measurable : MeasurableSet (leads p route q) := by
  rw [cover]
  exact (paths p route q).finite_toSet.measurableSet_biUnion
    (fun _ _ => assignment_measurable _ _)

private theorem mass (μ : Measure World) :
    μ (leads p route q) = ∑ l ∈ paths p route q, μ (cell l) := by
  rw [cover]
  apply measure_biUnion_finset
  · intro l hl t ht ne
    apply Set.disjoint_left.mpr
    intro w a b
    exact ne (((on_path p l (Finset.mem_filter.mp hl).1 w).mp a).symm.trans
      ((on_path p t (Finset.mem_filter.mp ht).1 w).mp b))
  · exact fun _ _ => assignment_measurable _ _

def chance (t : Trace) := law (force t ⁻¹' leads p route q)

theorem joint (t : Trace) :
    law (leads p route q ∩ cell t) = chance p route q t * law (cell t) := by
  have a := mass p route q (law.restrict (cell t))
  rw [Measure.restrict_apply' (show MeasurableSet (cell t) from assignment_measurable _ _)] at a
  have b := mass p route q (law.map (force t))
  rw [Measure.map_apply (force_measurable t) (measurable p route q)] at b
  rw [a,chance,b,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  have meas : MeasurableSet (cell l) := assignment_measurable _ _
  rw [Measure.restrict_apply meas,Measure.map_apply (force_measurable t) meas,pair]

theorem formula (t : Trace) :
    chance p route q t = ∑ l ∈ paths p route q,
      if (cell l ∩ cell t).Nonempty then
        (256 : ENNReal)⁻¹ ^ (WhirLogSelection.seen l \ WhirLogSelection.seen t).card else 0 := by
  have b := mass p route q (law.map (force t))
  rw [Measure.map_apply (force_measurable t) (measurable p route q)] at b
  rw [chance,b]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Measure.map_apply (force_measurable t)
    (show MeasurableSet (cell l) from assignment_measurable _ _)]
  apply (ENNReal.mul_left_inj (show law (cell t) ≠ 0 by
    rw [cell,assignment_mass]; exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by finiteness))) (measure_ne_top law _)).mp
  rw [← pair,WhirLogSelection.joint]
  split
  · have e := Finset.card_sdiff_add_card_eq_card
      (show WhirLogSelection.seen t ⊆ WhirLogSelection.seen l ∪ WhirLogSelection.seen t from
        Finset.subset_union_right)
    rw [Finset.union_sdiff_right] at e
    rw [← e,pow_add,cell,assignment_mass]
    rfl
  · rw [zero_mul]

def peak := (logs q).sup (chance p route q)
def factor := ∑ a ∈ choices p route, peak p route a

theorem cap : factor p route ≤ (choices p route).card := by
  unfold factor
  have h (a : Audit) : peak p route a ≤ 1 :=
    Finset.sup_le fun _ _ => prob_le_one
  simpa using Finset.sum_le_sum (s := choices p route) (fun a _ => h a)

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamInfluence
