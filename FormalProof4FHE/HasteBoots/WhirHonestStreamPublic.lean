module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamInfluence
import all FormalProof4FHE.HasteBoots.WhirHonestStreamSeparated
import all FormalProof4FHE.HasteBoots.WhirHonestStreamInfluence

@[expose] public section
/-! Original unencoded audits after arbitrary public oracle access, charged by their accepting transcript probabilities. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamPublic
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
open WhirAuxFinish (cell)
open scoped Classical
noncomputable section

variable {X : Type} (p : Program X) (route : X → Request)

private theorem localBound (q : Audit) (e : Set World)
    (stable : ∀ w v, path q w = path q v → (w ∈ e ↔ v ∈ e))
    (hit : ∀ w ∈ e, value q w ≠ none) :
    law (leads p route q ∩ e) ≤ peak p route q * law e := by
  have det (w : World) : tape (path q w) ∈ e ↔ w ∈ e :=
    stable _ _ (congrArg Prod.snd (WhirAcceptTransfer.replay q w))
  have m := WhirHonestStreamInfluence.measurable p route q
  have a := WhirAuxFinish.sum_mass q (law.restrict (leads p route q)) e det hit
  rw [Measure.restrict_apply' m,Set.inter_comm] at a
  rw [a,WhirAuxFinish.sum_mass q law e det hit,Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  rw [Measure.restrict_apply' m,Set.inter_comm,joint]
  exact mul_le_mul_of_nonneg_right (Finset.le_sup (f := chance p route q)
    (Finset.mem_filter.mp ht).1) zero_le

theorem transfer (e : Audit → Set World)
    (stable : ∀ r w v, path (audit r) w = path (audit r) v →
      (w ∈ e (audit r) ↔ v ∈ e (audit r)))
    (hit : ∀ r w, w ∈ e (audit r) → value (audit r) w ≠ none)
    (ε : ENNReal) (bound : ∀ r, law (e (audit r)) ≤ ε) :
    law {w | w ∈ e (select p route w)} ≤ factor p route * ε := by
  let cover := fun q => leads p route q ∩ e q
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le (choices p route) cover).trans ?_)
  · intro w h
    exact Set.mem_iUnion₂.mpr ⟨_,reachable p route w,rfl,h⟩
  rw [factor,Finset.sum_mul]
  refine Finset.sum_le_sum fun q hq => ?_
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hq
  exact (localBound p route _ _ (stable _) (hit _)).trans
    (mul_le_mul_of_nonneg_left (bound _) zero_le)

theorem output : law (event (program p route) incorrect) ≤ factor p route * (1 / 2^81) := by
  refine (measure_mono ?_).trans (transfer p route (fun q => event q incorrect)
    WhirHonestStreamSeparated.stable ?_ _ WhirHonestStreamSeparated.wrong)
  · rintro w ⟨f,h,b⟩
    change value (program p route) w = some f at h
    rw [program,result] at h
    exact ⟨f,h,b⟩
  · rintro r w ⟨f,h,_⟩
    exact Option.ne_none_iff_exists'.mpr ⟨f,h⟩

theorem statement : law (loss (program p route)) ≤ factor p route * (1 / 2^78) := by
  refine (measure_mono ?_).trans (transfer p route loss determined ?_ _ risk)
  · rintro w ⟨f,h,b⟩
    rw [program,result] at h
    exact ⟨f,h,b⟩
  · rintro r w ⟨f,h,_⟩
    exact Option.ne_none_iff_exists'.mpr ⟨f,h⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamPublic
