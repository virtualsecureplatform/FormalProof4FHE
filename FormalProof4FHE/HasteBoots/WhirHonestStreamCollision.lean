module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamTag
import all FormalProof4FHE.HasteBoots.WhirHonestStreamExposure

@[expose] public section
/-! Charge tagged audit queries under the original oracle law, before conditioning on the selected preparation log. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamCollision
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirLogSelection (Trace record partition)
open WhirHonestStreamTag (Tag touched branch independent mass)
open WhirHonestStreamVerdict (bad determined risk)
open WhirHonestStreamDesign (Request audit)
open WhirHonestStreamExposure (part)
open WhirAuxFinish (cell)
open WhirLifetimeSearch (on_path)
open WhirPreludeCases (logs)
open scoped Classical
noncomputable section

variable {n : ℕ} (s : Tag n) (l : Trace) (r : Request)

def charge (t : Trace) := if s ∈ touched n t then law (cell t) else 0

def fee := ∑ t ∈ logs (record (audit r)), charge s t

private theorem row (t : Trace) (ht : t ∈ logs (record (audit r))) :
    law (cell t) * law (cell l) + law (cell t ∩ (branch s l ∩ bad r)) ≤
      law (cell t ∩ branch s l) + (law (cell t ∩ bad r) + charge s t) * law (cell l) := by
  by_cases h : s ∈ touched n t
  · rw [charge,ite_eq_left h,add_comm (law (cell t) * _)]
    exact add_le_add (measure_mono (fun _ m => ⟨m.1,m.2.1⟩))
      (mul_le_mul_of_nonneg_right le_add_self zero_le)
  rw [independent s l t h,charge,ite_eq_right h,add_zero]
  refine add_le_add le_rfl ?_
  rcases Set.eq_empty_or_nonempty (cell t ∩ (branch s l ∩ bad r)) with eq|⟨w,hw,_,yes⟩
  · rw [eq,measure_empty]
    exact zero_le
  have sub : cell t ⊆ bad r := fun v hv =>
    (determined r w v (((on_path _ t ht w).mp hw).trans ((on_path _ t ht v).mp hv).symm)).mp yes
  rw [Set.inter_eq_self_of_subset_left sub,← independent s l t h]
  exact measure_mono (fun _ m => ⟨m.1,m.2.1⟩)

theorem localBound :
    law (branch s l ∩ bad r) ≤ (law (bad r) + fee s r) * law (cell l) := by
  have h := Finset.sum_le_sum (row s l r)
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← partition,measure_univ,one_mul,
    ← part,Finset.sum_add_distrib,← part,mass,← Finset.sum_mul,Finset.sum_add_distrib,← part] at h
  exact (ENNReal.add_le_add_iff_left (measure_ne_top law (cell l))).mp h

private theorem count (v : World) (hit : v ∈ bad r) (t : Trace)
    (ht : t ∈ logs (record (audit r))) :
    ∑ a : Tag n, charge a t ≤ (2^48 : ENNReal) * law (cell t) := by
  obtain ⟨w,_,hw⟩ := WhirPreludeCases.realized.mp ht
  have eq : WhirLifetimeSearch.path (audit r) w = t := by
    rw [WhirLogSelection.recorded] at hw
    exact congrArg Prod.snd hw
  have le : (touched n t).card ≤ 2^48 := by
    rw [← eq]
    exact Finset.card_image_le.trans (WhirHonestStreamReach.streams r v w hit)
  unfold charge
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) zero_le

theorem total (v : World) (hit : v ∈ bad r) : ∑ a : Tag n, fee a r ≤ (2^48 : ENNReal) := by
  unfold fee
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun t h => count (n := n) r v hit t h)).trans ?_
  rw [← Finset.mul_sum,← partition,measure_univ,mul_one]

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamCollision
