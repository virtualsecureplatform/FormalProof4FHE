module
public import FormalProof4FHE.HasteBoots.HayateLookupBackend
public import FormalProof4FHE.HasteBoots.HayatePackedReader

@[expose] public section
/-!
# Batch certificates for the public PBS claim

Every map in the circuit certificate follows from reading the
corresponding data field or lookup job. Only the public key codewords
still need a comparison with the received word.
-/
namespace FormalProof4FHE.HasteBoots.HayatePackedCertificates

open HayateNative (Batch Fused Prefixed Switching KeyOut)
open HayateLocations (Version)
open HayateCircuit (Claim)
open HayateLookupSources (rotationPlan switchingPlan)
open HayateMultiplicity (Provided)
open HayatePayload (Stream)
open HayatePackedReader (gate sums extract)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

variable {g k : ℕ} {b : Batch} {xs : Stream}

def blind (v : Version) (c : Claim k) := HayatePackedBlindKey.pub v k c.statement.key.blind
def key (v : Version) (c : Claim k) := HayatePackedSwitching.pub v k c.statement.key.switching

theorem fused (a : Fused b g) (x : HayateProducts.Result 17) (c : Claim b.gates)
    (read : Provided (rotationPlan .fused b.gates b.bits) xs 0 (a.backend.registry x).data.tasks)
    (prod : HayatePackedRotation.product .fused b.size = a.shared.data)
    (late : ∀ i, (gate c i).1 = (a.gates i).residual ∧ (gate c i).2 = (a.gates i).mono.tables) :
    (HayatePublic.fused b).check (blind .fused c) a x c := by
  intro i
  rw [← prod]
  exact HayatePackedFused.layout (c.statement.gate i) b.size i (c.handoff i) _
    (HayateRecognizeLookup.main i b.fits (a.backend.address x) read)
    (a.gates i) (late i).1.symm (late i).2.symm

theorem prefixed (a : Prefixed b g) (x : HayateProducts.Result 17) (c : Claim b.gates)
    (read : Provided (rotationPlan .prefixed b.gates b.bits) xs 0 (a.backend.registry x).data.tasks)
    (prod : HayatePackedRotation.product .prefixed b.size = a.shared.data)
    (mono : (sums b.bits c).1 = a.extra.mono.tables)
    (finalSum : (sums b.bits c).2 = a.extra.finalSum) :
    (HayatePublic.prefixed b).check (blind .prefixed c) a x c := by
  intro i
  rw [← prod,← finalSum]
  exact HayatePrefixProduct.layout c b.size b.fits i _
    (HayateRecognizeLookup.main i b.fits (a.backend.address x) read) a.extra.mono mono.symm

theorem switching (v : Version) (a : Switching b g) (x : KeyOut b.gates) (c : Claim b.gates)
    (read : Provided (switchingPlan v b.gates b.bits) xs 1 (a.backend.registry x).data.tasks)
    (input : (fun i => HayatePackedSwitching.input i (c.handoff i)) = a.input)
    (prod : HayatePackedSwitching.product v b.size = a.shared.data)
    (late : ∀ i, extract c i = (a.extracts i).tables) :
    (HayatePublic.switching b).check (key v c) a x c := by
  intro i
  rw [← prod,← input]
  exact HayatePackedExtraction.layout v (c.handoff i) (c.outputs i) b.size i (c.statement.gate i) _
    ⟨v,HayateRecognizeLookup.key i b.fits (a.backend.address x) read⟩ (a.extracts i) (late i).symm

end
end FormalProof4FHE.HasteBoots.HayatePackedCertificates
