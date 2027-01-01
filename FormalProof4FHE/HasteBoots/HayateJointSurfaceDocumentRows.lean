module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceDocumentTables

@[expose] public section
/-! Compile the rotation and switching registries with their exact row addresses. -/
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

namespace Documents
namespace Tables
variable (t : Tables v k e)

def rotationRows : Registry (HayateLocations.count v k) 18 (k*54) 17 (20+e) :=
  compile HayateLookupRequests.main (HayateLookupRoutes.main v k) (roundOuter e)
    (by simp only [roundOuter]; omega) (by simp only [roundOuter]; omega)
    (rotationPlan v k e) (by rw [HayateLookupRoutes.rotation_sources]; rfl)
    t.main t.rotation t.mainPath (by decide) t.height

def switchingRows : Registry (keyCount k) 11 (k*25) 12 (10+e) :=
  compile HayateLookupRequests.key (HayateLookupRoutes.key v k) (HayateStack.switching e)
    (by simp only [HayateStack.switching]; omega)
    (by simp only [HayateStack.switching]; omega)
    (switchingPlan v k e) (by rw [HayateLookupRoutes.switching_sources]; rfl)
    t.key t.switching t.keyPath (by decide) (by have := t.height; omega)

theorem primary :
    Provided (rotationPlan v k e) t.page 0 t.rotationRows.data.tasks := by
  unfold rotationRows
  rw [tasks]
  exact t.rotation_read

theorem secondary :
    Provided (switchingPlan v k e) t.page 1 t.switchingRows.data.tasks := by
  unfold switchingRows
  rw [tasks]
  exact t.switching_read

/-- The product-tree shape and routing come from the same source,
independent of the early coins. -/
def mainBackend (X : Type) : Circuit.Backend (HayateLocations.count v k) 18 (k*54) 17 (20+e) X (roundOuter e) :=
  ⟨fun _ => t.rotationRows,fun _ => rfl⟩

def keyBackend (X : Type) : Circuit.Backend (keyCount k) 11 (k*25) 12 (10+e) X
    (HayateStack.switching e) :=
  ⟨fun _ => t.switchingRows,fun _ => rfl⟩

theorem main_address (X : Type) (x : X) :
    ((t.mainBackend X).registry x).addr = (HayateLookupRoutes.main v k).addr := rfl

theorem key_address (X : Type) (x : X) :
    ((t.keyBackend X).registry x).addr = (HayateLookupRoutes.key v k).addr := rfl

end Tables
end Documents

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
