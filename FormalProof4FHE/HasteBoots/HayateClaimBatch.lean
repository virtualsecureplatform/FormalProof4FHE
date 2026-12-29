module
public import FormalProof4FHE.HasteBoots.HayateClaimPlans

@[expose] public section
/-!
# Batch certificates from successful phase reads
-/
namespace FormalProof4FHE.HasteBoots.HayateClaimBatch

open HayateLocations (Version)
open HayateCircuit (Claim)
open HayateGeometryReader (Main Key)
open HayateNativeReader (Context)
open HayateReadProducts (shared sums start afterMain)
open HayatePayload (parent)
open HayatePackedCertificates (blind key)
open HayateClaimReader (rotated switched main_jobs key_jobs)
open HayateClaimPlans (Derives fused prefixed keys)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 21000

variable {g r : ℕ} (prof : Protocol16BlowupProfile) (b : HayateNative.Batch) (c : Claim b.gates)

theorem protocol16 (head : Context (Main .fused b.gates)) :
    Derives 0 (HayateNativeReader.fused (g := g) prof b) (fused c head) c (blind .fused c) := by
  intro p l ok
  obtain ⟨z,a,ctx,read⟩ := ok.middle
  obtain ⟨w,u,hu,first⟩ := ok.first 0 (by decide)
  simp only [HayateNativeReader.fused,HayateSubmissions.fusedData,(rotated hu).2] at first
  have data := (shared (parent w) start _ p.shared 0).mp first
  refine HayatePackedCertificates.fused p _ c (main_jobs ctx _ read) data.1 ?_
  intro i
  have fits : i.val*37 < (HayateSchedule.fusedLate b.gates).length := by
    rw [HayateSchedule.fusedLate,(HayateCollect.counts _ _).1,List.length_append,
      List.length_replicate,List.length_replicate]
    omega
  obtain ⟨t,h,hh,last⟩ := ok.last (i.val*37) fits
  simp only [HayateNativeReader.fused,HayateSubmissions.fusedData,(rotated hh).2] at last
  have endData := (HayateReadProducts.fused (parent t) (start.shift 17 6) _ p.gates _).mp last
    i le_rfl (by omega)
  exact ⟨endData.1,endData.2.1⟩

theorem protocol17 (head : Context (Main .prefixed b.gates)) :
    Derives 0 (HayateNativeReader.prefixed (g := g) prof b) (prefixed c head) c (blind .prefixed c) := by
  intro p l ok
  obtain ⟨z,a,ctx,read⟩ := ok.middle
  obtain ⟨w,u,hu,first⟩ := ok.first 0 (by decide)
  obtain ⟨t,h,hh,last⟩ := ok.last 0
    (by simp [HayateSchedule.prefixLate])
  simp only [HayateNativeReader.prefixed,HayateSubmissions.prefixData,(rotated hu).2] at first
  simp only [HayateNativeReader.prefixed,HayateSubmissions.prefixData,(rotated hh).2] at last
  have data := (shared (parent w) start _ p.shared 0).mp first
  have endData := (sums (parent t) (start.shift 17 6) _ p.extra 0).mp last
  exact HayatePackedCertificates.prefixed p _ c (main_jobs ctx _ read)
    data.1 endData.1.1 endData.2

theorem switching (v : Version) (size : r ≤ 138*1024+192) (pre : Bool) (head : Context (Key v b.gates)) :
    Derives 1 (HayateNativeReader.switching (g := g) prof b size pre) (keys c head) c (key v c) := by
  intro p l ok
  obtain ⟨z,a,ctx,read⟩ := ok.middle
  obtain ⟨w,u,hu,first⟩ := ok.first 0
    (by rw [HayateSchedule.keyEarly,List.length_append,(HayateProducts.count _).1]; omega)
  simp only [HayateNativeReader.switching,HayateSubmissions.keyData,(switched hu).2] at first
  erw [HayateMessageRead.pair_eq,Option.some.injEq] at first
  have data := (shared (parent w) (afterMain pre b.gates b.bits) _ p.shared _).mp first.2
  refine HayatePackedCertificates.switching v p _ c (key_jobs ctx _ read) first.1 data.1 ?_
  intro i
  have fits : i.val*9 < (HayateSchedule.keyLate b.gates).length := by
    rw [HayateSchedule.keyLate,(HayateCollect.counts _ _).1,List.length_replicate]
    omega
  obtain ⟨t,h,hh,last⟩ := ok.last (i.val*9) fits
  simp only [HayateNativeReader.switching,HayateSubmissions.keyData,(switched hh).2] at last
  have endData := (HayateReadProducts.keys (parent t) ((afterMain pre b.gates b.bits).shift 7 6)
    _ p.extracts _).mp last i le_rfl (by omega)
  exact endData.1

end
end FormalProof4FHE.HasteBoots.HayateClaimBatch
