module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceDocumentRows

@[expose] public section
/-! Construct the public product tables from the normalized statement. -/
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

/-- The product messages and evaluations left after reconstructing the
public operand tables. Covers the one-gate and per-gate products. -/
structure ProductData (n t : ℕ) where
  proof : HayateZero.Proof (HayateHadamard.shape t) n
  values : Factor t → V

structure FoldData (n t g : ℕ) where
  proofs : Fin 6 → HayateZero.Proof (HayateHadamard.shape t) n
  values : Fin 6 → HayateHadamard.Input t g → V

def ProductData.single (data : ProductData n t) (publicData : HayateHadamard.Data r d n t 0) :
    HayateSingle.Plain r d n t :=
  ⟨publicData,data.proof,data.values⟩

def ProductData.product (data : ProductData n 1)
    (columns : Factor 1 → HayateMatrix.Source r d (n+1)) : Product r d n :=
  ⟨data.proof,columns,data.values⟩

def FoldData.shared (data : FoldData n t g) (publicData : HayateHadamard.Data r d n t g) :
    HayateProducts.Proof r d n t g :=
  ⟨publicData,data.proofs,data.values⟩

def ProductData.fused (data : ProductData 17 1) (c : Statement k) (i : Fin k) :
    FusedGate (HayateLocations.count .fused k) :=
  ⟨(gate c i).1,data.product (gate c i).2⟩

def ProductData.prefixed (data : ProductData (17+e) 1) (c : Statement k) :
    HayateNative.Prefix (HayateLocations.count .prefixed k) k e :=
  ⟨data.product (sums e c).1,(sums e c).2⟩

def ProductData.switching (data : ProductData 7 1) (c : Statement k) (i : Fin k) :
    Product (keyCount k) 11 7 :=
  data.product (HayatePackedReader.extract c i)

end Documents

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
