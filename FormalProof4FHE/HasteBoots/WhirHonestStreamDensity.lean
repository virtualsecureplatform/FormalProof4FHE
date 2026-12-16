module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamOptions
import all FormalProof4FHE.HasteBoots.WhirHonestStreamInfluence
import all FormalProof4FHE.HasteBoots.WhirHonestStreamSeparated

@[expose] public section
/-! Transfer fixed audit risks using the actual probability mass of excess selection. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamDensity
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open WhirHonestStreamInfluence (Audit select choices leads reachable chance peak factor joint)
open WhirHonestStreamDesign (Request audit)
open WhirHonestStreamVerdict (loss bad risk determined)
open WhirHonestStreamRouting (program)
open WhirHonestSelectedVerifier (incorrect)
open WhirAcceptTransfer (event)
open WhirHonestAdaptivePlan (value result)
open WhirLifetimeSearch (path)
open WhirSharedMachine (shared)
open WhirPreludeCases (logs tape)
open WhirLogSelection (Trace)
open WhirAuxFinish (cell)
open scoped Classical
noncomputable section

variable {X : Type} (p : Program X) (route : X → Request)

def base (q : Audit) := law (leads p route q)

theorem prior (q : Audit) : base p route q = chance p route q [] := by
  have eq : WhirSelectionBias.force [] = id := by
    funext w c
    simp [WhirSelectionBias.force,WhirLogSelection.seen,ObservationReplay.footprint]
  rw [chance,eq,Set.preimage_id,base]

theorem total : ∑ q ∈ choices p route, base p route q = 1 := by
  have cover : (⋃ q ∈ choices p route, leads p route q) = Set.univ :=
    Set.eq_univ_of_forall fun w => Set.mem_iUnion₂.mpr ⟨_,reachable p route w,rfl⟩
  unfold base
  rw [← measure_biUnion_finset,cover,measure_univ]
  · intro a _ b _ h
    exact Set.disjoint_left.mpr fun _ ha hb => h (Eq.trans (Eq.symm ha) hb)
  · exact fun q _ => WhirHonestStreamInfluence.measurable p route q

variable (k : ENNReal) (keep : Audit → Trace → Prop)

def excess (q : Audit) := ∑ t ∈ logs q,
  if keep q t then (chance p route q t - k * base p route q) * law (cell t) else 0

def cost := ∑ q ∈ choices p route, excess p route k keep q

private theorem localBound (q : Audit) (e : Set World)
    (stable : ∀ w v, path q w = path q v → (w ∈ e ↔ v ∈ e))
    (hit : ∀ w ∈ e, value q w ≠ none) :
    law (leads p route q ∩ {w | w ∈ e ∧ keep q (path q w)}) ≤
      k * base p route q * law e + excess p route k keep q := by
  let d := {w | w ∈ e ∧ keep q (path q w)}
  have det (w : World) : tape (path q w) ∈ d ↔ w ∈ d := by
    have same : path q (tape (path q w)) = path q w :=
      congrArg Prod.snd (WhirAcceptTransfer.replay q w)
    exact and_congr (stable _ _ same) (by rw [same])
  have m := WhirHonestStreamInfluence.measurable p route q
  have a := WhirAuxFinish.sum_mass q (law.restrict (leads p route q)) d det
    (fun w h => hit w h.1)
  rw [Measure.restrict_apply' m,Set.inter_comm] at a
  have sub : d ⊆ e := fun _ h => h.1
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (measure_mono sub) zero_le) le_rfl)
  rw [a,WhirAuxFinish.sum_mass q law d det (fun w h => hit w h.1),Finset.mul_sum]
  unfold excess
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t ht => ?_
  by_cases h : tape t ∈ d
  · have ht' : path q (tape t) = t := (Finset.mem_filter.mp ht).2.1
    have ok : keep q t := ht' ▸ (show keep q (path q (tape t)) from h.2)
    rw [ite_eq_left h,ite_eq_left h,ite_eq_left ok,Measure.restrict_apply' m,Set.inter_comm,joint,
      ← add_mul,add_comm]
    exact mul_le_mul_of_nonneg_right le_tsub_add zero_le
  · rw [ite_eq_right h]
    exact zero_le

theorem transfer (e : Audit → Set World)
    (stable : ∀ r w v, path (audit r) w = path (audit r) v →
      (w ∈ e (audit r) ↔ v ∈ e (audit r)))
    (hit : ∀ r w, w ∈ e (audit r) → value (audit r) w ≠ none)
    (ε : ENNReal) (bound : ∀ r, law (e (audit r)) ≤ ε) :
    law {w | w ∈ e (select p route w) ∧ keep (select p route w) (path (select p route w) w)}
      ≤ k * ε + cost p route k keep := by
  let cover := fun q => leads p route q ∩ {w | w ∈ e q ∧ keep q (path q w)}
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le (choices p route) cover).trans ?_)
  · intro w h
    exact Set.mem_iUnion₂.mpr ⟨_,reachable p route w,rfl,h⟩
  have eq : k * ε = ∑ q ∈ choices p route, k * base p route q * ε := by
    rw [← Finset.sum_mul,← Finset.mul_sum,total,mul_one]
  rw [eq,cost,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q hq => ?_
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hq
  exact (localBound p route k keep _ _ (stable _) (hit _)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (bound _) zero_le) le_rfl)

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamDensity
