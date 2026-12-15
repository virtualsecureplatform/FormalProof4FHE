module
public import FormalProof4FHE.HasteBoots.WhirHonestEncodedStage

@[expose] public section
/-! Recover the common codeword and DEEP encoding for both branches
after the stage writer has filled the registered package. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestEncodedPackage
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirStageReader (Spec Package)
open WhirLookupRegistration (Setup)
open WhirHonestEncodedReader (Bank Uses Encoded resized fits)
open WhirHonestPackageSampler (Recipe generate left right fill assemble)
open WhirHonestLoop (Run)
open WhirHonestDeepFields (Fits)
open WhirHonestResolved (batch)
open WhirOtp (Memory)
noncomputable section

variable {s t : Setup} {n m k pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (pr : Digest) (fuel : ℕ) (a : Memory) (x : Recipe l z s t n m k)
    (b : Bank rl) (d : Bank rr)
    {w : World} {obs : List Observation} {pkg : Package l z s t n m k}

theorem encoded (bl : Uses l b) (dr : Uses z d) (run : Run w (generate pr fuel a x) pkg obs) :
    Encoded (b x.br.head) (batch pr pkg.left) ∧ Encoded (d x.ks.head) (batch pr pkg.right) := by
  obtain ⟨out,ok,rfl⟩ := (WhirHonestPackageSampler.exact_run pr fuel a x).mp run
  let p := fill x out
  have eq := WhirHonestPackageWriter.payloads a p (left x) (right x) x.flags
  obtain ⟨_,_,br,ks,_⟩ := (WhirHonestStagePair.split pr fuel a x.br x.ks
    (b := p.left.payload) (d := p.right.payload)).mp ok
  unfold batch assemble
  rw [eq.1,eq.2]
  exact ⟨WhirHonestEncodedStage.sampled _ b pr fuel a x.br (resized l b x.base.leftWidth bl) br,
    WhirHonestEncodedStage.sampled _ d pr fuel a x.ks (resized z d x.base.rightWidth dr) ks⟩

theorem compatible (bl : Uses l b) (dr : Uses z d)
    (bs : (b x.br.head).rows = x.br.src.v) (ds : (d x.ks.head).rows = x.ks.src.v)
    (run : Run w (generate pr fuel a x) pkg obs) :
    Fits (left x).v (batch pr pkg.left) ∧ Fits (right x).v (batch pr pkg.right) := by
  obtain ⟨br,ks⟩ := encoded pr fuel a x b d bl dr run
  have hb := fits _ _ br
  have hd := fits _ _ ks
  rw [bs] at hb
  rw [ds] at hd
  exact ⟨hb,hd⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestEncodedPackage
