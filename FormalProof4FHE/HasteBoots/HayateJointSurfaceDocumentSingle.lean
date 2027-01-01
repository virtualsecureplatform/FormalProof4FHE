module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceDocumentBatch

@[expose] public section
/-! Derive single-gate registration for both versions with their plain product checks. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateLocations (Version count keyCount)
open HayateMultiplicity (Counts Provided fill)
open HayateMultiplicity renaming Valid → CountsValid, codec → countsCodec
open HayateLookupSources (rotationPlan switchingPlan)
open HayateBundles (Tuple)
open HayatePayload (Stream message atSlot)
open HayateProductTree renaming Path → TreePath
open HayateRegistry (Registry)
open HayateLookupRoutes (Routes)
open HayateLookupRequests (Spec)
open HayateStack (roundOuter)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

variable {v : Version} {r d g n k e j s : ℕ}
open HayateHadamard (Factor)
open HayateAtomic (V)
open HayateNative (Batch Product FusedGate)
open Circuit (Statement)
open HayatePackedReader (gate sums extract)
variable {t : ℕ} {b : Batch}

namespace Documents

/-- Single-gate verification uses the two plain products, with no
shared-key trials. The version fixes the two rotation layouts. -/
structure Single where
  main : ProductData 17 16
  mono : ProductData 17 1
  key : ProductData 7 13
  extract : ProductData 7 1

namespace Single
variable (data : Single) (c : Statement 1)

def fused (tab : Tables .fused 1 0) : Circuit.Single.Fused 54 :=
  ⟨data.main.single (HayatePackedRotation.product .fused (k := 0) (by decide)),
    data.mono.fused c 0,tab.mainBackend _⟩

def prefixed (tab : Tables .prefixed 1 0) : Circuit.Single.Prefixed 54 :=
  ⟨data.main.single (HayatePackedRotation.product .prefixed (k := 0) (by decide)),
    data.mono.prefixed c,tab.mainBackend _⟩

def switching (tab : Tables v 1 0) : Circuit.Single.Switching 25 :=
  ⟨HayatePackedSwitching.input (0 : Fin 1) (c.handoff 0),
    data.key.single (HayatePackedSwitching.product v (k := 0) (by decide)),
    data.extract.switching c 0,tab.keyBackend _⟩

theorem fused_registered (tab : Tables .fused 1 0) (z : Circuit.Single.FusedResult) :
    (data.fused c tab).Registered z c tab.page :=
  ⟨tab.primary,rfl,rfl,rfl⟩

theorem prefixed_registered (tab : Tables .prefixed 1 0) (z : Circuit.Single.PrefixResult) :
    (data.prefixed c tab).Registered z c tab.page :=
  ⟨tab.primary,rfl,rfl,rfl⟩

theorem switching_registered (tab : Tables v 1 0) (z : Circuit.Single.KeyResult) :
    (data.switching c tab).Registered z c tab.page v :=
  ⟨tab.secondary,rfl,rfl,rfl⟩

end Single
end Documents

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
