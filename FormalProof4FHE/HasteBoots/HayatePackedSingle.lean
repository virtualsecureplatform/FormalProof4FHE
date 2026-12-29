module
public import FormalProof4FHE.HasteBoots.HayatePackedCertificates

@[expose] public section
/-!
# Single gate certificates

The fused layout uses the older direct commitment order. The
prefix layout uses the stacked order even for one gate. The key
version is taken from the same lookup plan as the public rows.
-/
namespace FormalProof4FHE.HasteBoots.HayatePackedSingle

open HayateSingle (Fused Prefixed Switching mainX keyX)
open HayateLocations (Version)
open HayateCircuit (Claim)
open HayateLookupSources (rotationPlan switchingPlan)
open HayateMultiplicity (Provided)
open HayatePayload (Stream)
open HayatePackedReader (gate sums extract)
open HayatePackedCertificates (blind key)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

variable {g : ℕ} {xs : Stream}

theorem fused (a : Fused g) (x : mainX) (c : Claim 1)
    (read : Provided (rotationPlan .fused 1 0) xs 0 (a.backend.registry x).data.tasks)
    (prod : HayatePackedRotation.product .fused (k := 0) (by decide) = a.product.data)
    (tests : (gate c 0).1 = a.gate.residual) (mono : (gate c 0).2 = a.gate.mono.tables) :
    HayatePublic.single16.check (blind .fused c) a x c := by
  intro i
  obtain rfl : i = 0 := by omega
  rw [← prod]
  exact HayatePackedFused.layout (k := 0) (e := 0) (c.statement.gate 0) (by decide) 0 (c.handoff 0) _
    (HayateRecognizeLookup.main (k := 1) (e := 0) 0 le_rfl (a.backend.address x) read)
    a.gate tests.symm mono.symm

theorem prefixed (a : Prefixed g) (x : mainX) (c : Claim 1)
    (read : Provided (rotationPlan .prefixed 1 0) xs 0 (a.backend.registry x).data.tasks)
    (prod : HayatePackedRotation.product .prefixed (k := 0) (by decide) = a.product.data)
    (mono : (sums 0 c).1 = a.gate.mono.tables)
    (finalSum : (sums 0 c).2 = a.gate.finalSum) :
    HayatePublic.single17.check (blind .prefixed c) a x c := by
  intro i
  rw [← prod,← finalSum]
  exact HayatePrefixProduct.layout c (by decide) le_rfl i _
    (HayateRecognizeLookup.main i le_rfl (a.backend.address x) read) a.gate.mono mono.symm

theorem switching (v : Version) (a : Switching g) (x : keyX) (c : Claim 1)
    (read : Provided (switchingPlan v 1 0) xs 1 (a.backend.registry x).data.tasks)
    (input : HayatePackedSwitching.input (0 : Fin 1) (c.handoff 0) = a.input)
    (prod : HayatePackedSwitching.product v (k := 0) (by decide) = a.product.data)
    (late : extract c 0 = a.extract.tables) :
    HayatePublic.singleKey.check (key v c) a x c := by
  intro i
  obtain rfl : i = 0 := by omega
  rw [← prod,← input]
  exact HayatePackedExtraction.layout (k := 0) (e := 0) v (c.handoff 0) (c.outputs 0) (by decide) 0
    (c.statement.gate 0) _ ⟨v,HayateRecognizeLookup.key (k := 1) (e := 0) 0 le_rfl (a.backend.address x) read⟩
    a.extract late.symm

end
end FormalProof4FHE.HasteBoots.HayatePackedSingle
