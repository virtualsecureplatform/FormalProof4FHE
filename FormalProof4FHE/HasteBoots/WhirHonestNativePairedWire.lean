module
public import FormalProof4FHE.HasteBoots.WhirHonestNativePairedRun

@[expose] public section
/-! Install both initialized mask rows in one registration. The registered
arithmetic, row pointers and sampled stage transcripts stay unchanged. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativePairedWire
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirStageReader (Package Spec resize make)
open WhirRootRegistration (Registry packets)
open WhirHonestNativeBlinding (Blinding)
open WhirHonestNativeVeilReader (setRow input copy)
open WhirHonestStageSampler (replay)
open WhirLookupRegistration (Setup)
open WhirOtp (Memory)
noncomputable section

variable {br ks : Setup} {n m k pl pk : ℕ} {l : Spec pl 186} {z : Spec pk 25}
    (p : Package l z br ks n m k) (a : Memory) (pr : Digest)
    (v : Blinding 186) (u : Blinding 25)

def left : WhirHonestNativeMinePlan.Packet := ⟨_,resize l p.leftWidth,p.left.payload,a⟩
def right : WhirHonestNativeSwitchPacket.Packet := ⟨_,resize z p.rightWidth,p.right.payload,a⟩

local notation "B" => resize l p.leftWidth
local notation "D" => resize z p.rightWidth
local notation "L" => setRow B (input v a pr B)
local notation "R" => setRow D (input u a pr D)

set_option maxRecDepth 4096

def update {s : Setup} {r : ℕ} {c : WhirGkrLayout.Chain s n m}
    {d : WhirGkrTerminal.Data s} {cfg : Spec d.shape.extra r}
    (b : WhirStageReader.Branch c d cfg) (f : Input → WhirLiftBatch.Row (2^20)) :
    WhirStageReader.Branch c d (setRow cfg f) :=
  ⟨b.reg,copy cfg f b.payload⟩

variable (f g : Input → WhirLiftBatch.Row (2^20))

def replaceRows : Package (setRow B f) (setRow D g) br ks n m k :=
  ⟨p.job,p.space,rfl,rfl,update p.left f,update p.right g⟩

theorem same : make (replaceRows p f g) = make p := by
  unfold make
  dsimp only [replaceRows,update,WhirStageReader.check,WhirStageReader.lift,
    setRow,copy,resize]

theorem unchanged (fuel : ℕ) :
    replay _ pr fuel (replaceRows p f g).left.payload = replay _ pr fuel p.left.payload ∧
    replay _ pr fuel (replaceRows p f g).right.payload = replay _ pr fuel p.right.payload := by
  exact ⟨WhirHonestNativeVeilReader.wire pr B f p.left.payload fuel,
    WhirHonestNativeVeilReader.wire pr D g p.right.payload fuel⟩

def initialized : Package L R br ks n m k :=
  replaceRows p (input v a pr B) (input u a pr D)

def constant : Registry l z br ks n m k :=
  ⟨fun _ => p,fun _ => p.left.payload,fun _ => p.right.payload⟩

def registry := constant (initialized p a pr v u)

variable (parent : WhirAuxFork.Parent)

theorem selected : packets (constant p) parent = p := rfl

theorem arithmetic : make (initialized p a pr v u) = make p :=
  same p (input v a pr B) (input u a pr D)

theorem receipts (fuel : ℕ) :
    replay _ pr fuel (initialized p a pr v u).left.payload = replay _ pr fuel p.left.payload ∧
    replay _ pr fuel (initialized p a pr v u).right.payload = replay _ pr fuel p.right.payload :=
  unchanged p pr (input v a pr B) (input u a pr D) fuel
end
end FormalProof4FHE.HasteBoots.WhirHonestNativePairedWire
