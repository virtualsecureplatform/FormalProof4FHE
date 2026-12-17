module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeVeilReader

@[expose] public section
/-! Install the selected mask reader before building the collector request.
The collector may retarget the stage and replace its sampled challenges. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskStage
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNativeStage (Stage bank)
open WhirHonestNativeAllocation (equations gates)
open WhirHonestNativeAnchor (attach)
open WhirHonestNativeBlinding (Blinding install)
open WhirHonestNativeVeilReader (setRow copy)
open WhirHonestWorldReader (reader)
open WhirHonestEncodedReader (spec)
open WhirStageReader (Spec Branch)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
noncomputable section

abbrev Init := Input → WhirLiftBatch.Row (2^20)

variable {s : Setup} {r p n m : ℕ} {c : Chain s equations gates} {d : Data s}
    (b : Stage c d r) (f : Init)

def put : Stage c d r where
  cfg := setRow b.cfg f
  routes := b.routes
  reg := b.reg
  source := ⟨b.source.src,b.source.head,b.source.middle,b.source.suffix,b.source.size,b.source.width⟩
  tails := b.tails
  bounded := b.bounded
  member := b.member

theorem anchored (xs : Input) : attach (put b f) xs = put (attach b xs) f := rfl
theorem blinded (v : Blinding r) : install v (put b f) = put (install v b) f := rfl

theorem encoded : spec (put b f).cfg (bank (put b f)) = setRow (spec b.cfg (bank b)) f := rfl

theorem sampled (cfg : Spec p r) (pr : Digest) (fuel : ℕ) (w : World) :
    reader (setRow cfg f) pr fuel w = setRow (reader cfg pr fuel w) f := rfl

variable {ch : Chain s n m} {cfg : Spec d.shape.extra r} (z : Branch ch d cfg)
def changeRow : Branch ch d (setRow cfg f) := ⟨z.reg,copy cfg f z.payload⟩

theorem retarget (fresh : Chain s n m) :
    WhirHonestRequery.spec (changeRow f z) fresh =
    setRow (WhirHonestRequery.spec z fresh) f := rfl
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskStage
