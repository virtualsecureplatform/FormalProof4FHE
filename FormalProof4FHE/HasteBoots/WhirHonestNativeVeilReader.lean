module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeVeilPackets

@[expose] public section
/-! Initialize the mask row from the selected reader. Only the initial
row changes. All packet and challenge fields use the original prefix. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeVeilReader
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNativeBlinding (Blinding Sent)
open WhirHonestNativeIssuance (initial mask claims paid)
open WhirHonestNativeUnmask (source bank frame unmasked)
open WhirHonestNativeRows (Issued)
open WhirHonestNativeSymbols (polys)
open WhirHonestEncodedReader (Encoded)
open WhirHonestLogs (Local)
open WhirStageReader (Spec Message Branch read pre)
open WhirOtp (Memory)
open WhirLiftBatch (unblind)
noncomputable section

variable {r p : ℕ} (v : Blinding r) (a : Memory) (pr : Digest) (cfg : Spec p r)

def setRow (f : Input → WhirLiftBatch.Row (2^20)) : Spec p r :=
  {cfg with base := fun xs => {cfg.base xs with init := f xs}}

def input (xs : Input) := initial v a (read cfg pr xs)

def configure := setRow cfg (input v a pr cfg)

variable (f : Input → WhirLiftBatch.Row (2^20))
local notation "C" => setRow cfg f
def copy (msg : Message cfg) : Message C :=
  ⟨msg.head,msg.values,msg.cross,msg.middle,msg.suffix,msg.out,msg.rhs,msg.headLen,msg.midLen⟩

theorem readback (xs : Input) :
    read C pr xs = {read cfg pr xs with init := f xs} := rfl

theorem initialized (xs : Input) :
    (read C pr xs).init = f xs := rfl

theorem wire (msg : Message cfg) (fuel : ℕ) :
    WhirHonestStageSampler.replay C pr fuel (copy cfg f msg) =
      WhirHonestStageSampler.replay cfg pr fuel msg := rfl

variable {s : WhirLookupRegistration.Setup} {n m : ℕ} {c : WhirGkrLayout.Chain s n m}
    {d : WhirGkrTerminal.Data s} {l : Spec d.shape.extra r}
    (fuel : ℕ) (z : Branch c d l) (x : WhirHonestPointers.Plan s r) (w : World)
local notation "D" => read l pr (pre l z.payload)
local notation "L" => setRow l f
local notation "M" => copy l f z.payload

theorem issued (h : Local pr fuel a z x w) (sent : Sent v l z.payload)
    (enc : Encoded (bank v x.v) D) (init : f (pre l z.payload) = initial v a D) :
    Issued (polys (source v x.v a D)) pr L M := by
  have bytes := frame v a l z.payload pr (paid a pr fuel z x w h) sent
  refine ⟨bytes.1,bytes.2,?_,?_⟩
  · change unblind (f (pre l z.payload)) _ = _
    rw [init]
    exact mask v a D (WhirMainStages.opening L M pr) rfl rfl
  · exact unmasked v x.v a D enc (claims a pr fuel z x w h)
      (WhirMainStages.opening L M pr) rfl rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeVeilReader
