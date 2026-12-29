module
public import FormalProof4FHE.HasteBoots.HayateNativePrefix
public import FormalProof4FHE.HasteBoots.HayateStagePrefix

@[expose] public section
/-!
# Data presented before requests in the six native role variants

Each reached opening is represented by its BatchFold packet and
either the main LiftWHIR or the plain switching proof. These views
allow the layout checks and terminal tests to take place after the
last challenge.
-/
namespace FormalProof4FHE.HasteBoots.HayateVisible

open HayatePresentation (View)
open HayateRolePrefix (Seen linked)
open HayateNativePrefix
open HayateNative (Batch fusedRole prefixRole keyRole)
open HayateStage (Stage)
open HayateStagePrefix (Format main key)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 21000

variable {d r g : ℕ} {bs : List Bool}

def opening (v : HayateStagePrefix.Format d r bs) : View (fun s : Stage d r bs => s.verify) :=
  View.represented v.stage v.guide

variable (prof : Protocol16BlowupProfile) (b : Batch)

def main16 : Seen (fusedRole (g := g) b) :=
  linked _ (first16 b) (last16 b) (opening (main prof b.rows16)) (by decide)
    (by have := b.limits.1; omega)

def main17 : Seen (prefixRole (g := g) b) :=
  linked _ (first17 b) (last17 b) (opening (main prof b.rows17)) (by decide)
    (by have := b.limits.1; omega)

def switching : Seen (keyRole (g := g) b) :=
  linked _ (firstKey b) (lastKey b) (opening (key prof (g := b.gates) b.size)) (by decide)
    (by have := b.limits.1; omega)

def single16 : Seen (HayateSingle.fused (g := g)) :=
  linked _ start16 end16 (opening (main prof 162)) (by decide) (by decide)

def single17 : Seen (HayateSingle.prefixed (g := g)) :=
  linked _ start17 end17 (opening (main prof 156)) (by decide) (by decide)

def singleKey : Seen (HayateSingle.switching (g := g)) :=
  linked _ startKey endKey (opening (key prof (g := 1) (by decide))) (by decide) (by decide)

end
end FormalProof4FHE.HasteBoots.HayateVisible
