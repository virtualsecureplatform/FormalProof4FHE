module
public import FormalProof4FHE.HasteBoots.HayateClaimPlans

@[expose] public section
/-!
# Single gate certificates from successful phase reads
-/
namespace FormalProof4FHE.HasteBoots.HayateClaimSingle

open HayateLocations (Version)
open HayateCircuit (Claim)
open HayateGeometryReader (Main Key)
open HayateNativeReader (Context)
open HayateReadProducts (plain gate sums product start afterMain)
open HayatePayload (parent)
open HayatePackedCertificates (blind key)
open HayateClaimReader (rotated switched main_jobs key_jobs)
open HayateClaimPlans (Derives one16 one17 oneKey)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 21000

variable {g r : ℕ} (prof : Protocol16BlowupProfile) (c : Claim 1)

theorem fused (head : Context (Main .fused 1)) :
    Derives 0 (HayateNativeReader.one16 (g := g) prof) (one16 c head) c (blind .fused c) := by
  intro p l ok
  obtain ⟨z,a,ctx,read⟩ := ok.middle
  obtain ⟨w,u,hu,first⟩ := ok.first 0 (by decide)
  obtain ⟨t,b,hb,last⟩ := ok.last 0 (by decide)
  simp only [HayateNativeReader.one16,HayateSubmissions.single16,(rotated hu).2] at first
  simp only [HayateNativeReader.one16,HayateSubmissions.single16,(rotated hb).2] at last
  have data := (plain (parent w) start _ p.product 0).mp first
  have endData := (gate (parent t) (start.shift 17 1) _ p.gate 0).mp last
  exact HayatePackedSingle.fused p _ c (main_jobs ctx _ read)
    data.1 endData.1 endData.2.1

theorem prefixed (head : Context (Main .prefixed 1)) :
    Derives 0 (HayateNativeReader.one17 (g := g) prof) (one17 c head) c (blind .prefixed c) := by
  intro p l ok
  obtain ⟨z,a,ctx,read⟩ := ok.middle
  obtain ⟨w,u,hu,first⟩ := ok.first 0 (by decide)
  obtain ⟨t,b,hb,last⟩ := ok.last 0 (by decide)
  simp only [HayateNativeReader.one17,HayateSubmissions.single17,(rotated hu).2] at first
  simp only [HayateNativeReader.one17,HayateSubmissions.single17,(rotated hb).2] at last
  have data := (plain (parent w) start _ p.product 0).mp first
  have endData := (sums (parent t) (start.shift 17 1) _ p.gate 0).mp last
  exact HayatePackedSingle.prefixed p _ c (main_jobs ctx _ read)
    data.1 endData.1.1 endData.2

theorem switching (v : Version) (size : r ≤ 138*1024+192) (pre : Bool) (head : Context (Key v 1)) :
    Derives 1 (HayateNativeReader.oneKey (g := g) prof size pre) (oneKey c head) c (key v c) := by
  intro p l ok
  obtain ⟨z,a,ctx,read⟩ := ok.middle
  obtain ⟨w,u,hu,first⟩ := ok.first 0 (by decide)
  obtain ⟨t,b,hb,last⟩ := ok.last 0 (by decide)
  simp only [HayateNativeReader.oneKey,HayateSubmissions.singleKey,(switched hu).2] at first
  erw [HayateMessageRead.pair_eq,Option.some.injEq] at first
  simp only [HayateNativeReader.oneKey,HayateSubmissions.singleKey,(switched hb).2] at last
  have data := (plain (parent w) (afterMain pre 1 0) _ p.product 0).mp first.2
  have endData := (product (parent t) ((afterMain pre 1 0).shift 7 1) _ p.extract 0).mp last
  exact HayatePackedSingle.switching v p _ c (key_jobs ctx _ read)
    first.1 data.1 endData.1

end
end FormalProof4FHE.HasteBoots.HayateClaimSingle
