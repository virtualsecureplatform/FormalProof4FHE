module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceDocumentProducts

@[expose] public section
/-! Derive batch registration for fused, prefix and switching products in every draw outcome. -/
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

/-- For a batch, both roles use six shared-product trials. -/
structure Folded (b : Batch) where
  main : FoldData 17 16 b.pred
  key : FoldData 7 13 b.pred
  extracts : Fin b.gates → ProductData 7 1

structure Fused (b : Batch) where
  shared : Folded b
  mono : Fin b.gates → ProductData 17 1

structure Prefixed (b : Batch) where
  shared : Folded b
  mono : ProductData (17+b.bits) 1

variable (c : Statement b.gates)

def Fused.body (data : Fused b) (tab : Tables .fused b.gates b.bits) :
    Circuit.Fused b (b.gates*54) :=
  ⟨data.shared.main.shared (HayatePackedRotation.product .fused b.size),
    fun i => (data.mono i).fused c i,tab.mainBackend _⟩

def Prefixed.body (data : Prefixed b) (tab : Tables .prefixed b.gates b.bits) :
    Circuit.Prefixed b (b.gates*54) :=
  ⟨data.shared.main.shared (HayatePackedRotation.product .prefixed b.size),
    data.mono.prefixed c,tab.mainBackend _⟩

def Folded.body (data : Folded b) (tab : Tables v b.gates b.bits) :
    Circuit.Switching b (b.gates*25) :=
  ⟨(fun i => HayatePackedSwitching.input i (c.handoff i)),
    data.key.shared (HayatePackedSwitching.product v b.size),
    fun i => (data.extracts i).switching c i,tab.keyBackend _⟩

theorem Fused.registered (data : Fused b) (tab : Tables .fused b.gates b.bits)
    (z : Circuit.FusedResult b) : (data.body c tab).Registered z c tab.page :=
  ⟨tab.primary,rfl,fun _ => ⟨rfl,rfl⟩⟩

theorem Prefixed.registered (data : Prefixed b) (tab : Tables .prefixed b.gates b.bits)
    (z : Circuit.PrefixResult b) : (data.body c tab).Registered z c tab.page :=
  ⟨tab.primary,rfl,rfl,rfl⟩

theorem Folded.registered (data : Folded b) (tab : Tables v b.gates b.bits)
    (z : Circuit.KeyResult b) : (data.body c tab).Registered z c tab.page v :=
  ⟨tab.secondary,rfl,rfl,fun _ => rfl⟩

end Documents

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
