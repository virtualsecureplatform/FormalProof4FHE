module
public import FormalProof4FHE.HasteBoots.HayateUpdates
public import FormalProof4FHE.HasteBoots.HayateNamed

@[expose] public section
/-!
# Native delayed request labels
-/
namespace FormalProof4FHE.HasteBoots.HayateSchemas

open HayateNamed (Schema)
open HayateLabels (printer)
open HayateStagePrefix (main key)
open HayateNative (Batch)
open HayateNativePrefix
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 21000

variable {g : ℕ} (prof : Protocol16BlowupProfile) (u : Batch)

def fused : Schema (HayatePublic.fused (g := g) u) (HayateVisible.main16 prof u)
    (main prof u.rows16) :=
  ⟨HayateUpdates.fused u,printer _ (first16 u) (last16 u) _ (by decide)
    (by have := u.limits.1; omega)⟩

def prefixed : Schema (HayatePublic.prefixed (g := g) u) (HayateVisible.main17 prof u)
    (main prof u.rows17) :=
  ⟨HayateUpdates.prefixed u,printer _ (first17 u) (last17 u) _ (by decide)
    (by have := u.limits.1; omega)⟩

def switching : Schema (HayatePublic.switching (g := g) u) (HayateVisible.switching prof u)
    (key prof (g := u.gates) u.size) :=
  ⟨HayateUpdates.switching u,printer _ (firstKey u) (lastKey u) _ (by decide)
    (by have := u.limits.1; omega)⟩

def single16 : Schema (HayatePublic.single16 (g := g)) (HayateVisible.single16 prof)
    (main prof 162) :=
  ⟨HayateUpdates.single16,printer _ start16 end16 _ (by decide) (by decide)⟩

def single17 : Schema (HayatePublic.single17 (g := g)) (HayateVisible.single17 prof)
    (main prof 156) :=
  ⟨HayateUpdates.single17,printer _ start17 end17 _ (by decide) (by decide)⟩

def singleKey : Schema (HayatePublic.singleKey (g := g)) (HayateVisible.singleKey prof)
    (key prof (g := 1) (by decide)) :=
  ⟨HayateUpdates.singleKey,printer _ startKey endKey _ (by decide) (by decide)⟩

end
end FormalProof4FHE.HasteBoots.HayateSchemas
