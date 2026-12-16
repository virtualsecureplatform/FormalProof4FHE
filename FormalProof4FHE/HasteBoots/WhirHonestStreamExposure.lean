module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamVerdict

@[expose] public section
/-! Bound adaptive full-statement violations using distinct shared byte coordinates on the observed paths. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamExposure
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program)
open WhirHonestStreamDesign (Request audit)
open WhirHonestStreamVerdict (bad risk determined)
open WhirLifetimeSearch (path on_path)
open WhirLogSelection (record partition Trace overlap chosen fixed reuse)
open WhirAuxFinish (cell)
open WhirPreludeCases (logs)
open WhirHonestAdaptivePlan (value)
open scoped Classical
noncomputable section

variable (l : Trace) (r : Request) (k : ℕ)

def exposed : Set World := {w | w ∈ bad r ∧ overlap l (path (audit r) w) ≤ k}

private theorem part {X : Type} (p : Program X) (e : Set World) :
    law e = ∑ t ∈ logs (record p), law (cell t ∩ e) := by
  have h := partition p (law.restrict e)
  rw [Measure.restrict_apply_univ] at h
  rw [h]
  exact Finset.sum_congr rfl fun t _ => Measure.restrict_apply
    (show MeasurableSet (cell t) from assignment_measurable _ _)

private theorem pair (t : Trace) (ht : t ∈ logs (record (audit r))) :
    law (cell t ∩ (cell l ∩ exposed l r k)) ≤
      law (cell l) * 256^k * law (cell t ∩ bad r) := by
  rcases Set.eq_empty_or_nonempty (cell t ∩ (cell l ∩ exposed l r k)) with h | ⟨w,hw,_,yes,le⟩
  · rw [h,measure_empty]
    exact zero_le
  have eq := (on_path _ t ht w).mp hw
  rw [eq] at le
  have sub : cell t ⊆ bad r := by
    intro v hv
    exact (determined r w v (eq.trans ((on_path _ t ht v).mp hv).symm)).mp yes
  rw [Set.inter_eq_self_of_subset_left sub]
  exact (measure_mono (t := cell l ∩ cell t) (fun _ h => ⟨h.2.1,h.1⟩)).trans (reuse l t k (fun _ => le))

theorem localBound : law (cell l ∩ exposed l r k) ≤ law (cell l) * 256^k * (1 / 2^78) := by
  rw [part (audit r)]
  refine (Finset.sum_le_sum (pair l r k)).trans ?_
  rw [← Finset.mul_sum,← part]
  exact mul_le_mul_of_nonneg_left (risk r) zero_le

variable {X : Type} (p : Program X) (menu : X → Finset Request)

def failure : Set World := {w | ∃ a ∈ menu (value p w), w ∈ exposed (path p w) a k}

def average := ∑ t ∈ logs (record p), law (cell t) * (menu (chosen p t)).card

private theorem branch (t : Trace) (ht : t ∈ logs (record p)) :
    law (cell t ∩ failure k p menu) ≤
      law (cell t) * (menu (chosen p t)).card * (256^k * (1 / 2^78)) := by
  let options := menu (chosen p t)
  let event := fun a => cell t ∩ exposed t a k
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le options event).trans ?_)
  · rintro w ⟨hw,a,ha,hit⟩
    have eq : value p w = chosen p t := fixed p t ht w hw
    rw [eq] at ha
    rw [(on_path p t ht w).mp hw] at hit
    exact Set.mem_iUnion₂.mpr ⟨a,ha,hw,hit⟩
  · refine (Finset.sum_le_sum (fun a _ => localBound t a k)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    unfold options
    exact le_of_eq (by ring)

theorem weighted : law (failure k p menu) ≤ average p menu * (256^k * (1 / 2^78)) := by
  rw [part p,average,Finset.sum_mul]
  exact Finset.sum_le_sum (branch k p menu)

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamExposure
