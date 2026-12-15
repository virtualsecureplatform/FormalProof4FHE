module
public import FormalProof4FHE.HasteBoots.WhirHonestSeedRisk

@[expose] public section
/-! Change only the two challenge readers, preserving the registration,
source values, address map and scalar failure event across width casts. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestReaderBranch
open InputIndexedOracle
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirStageReader (Spec Message Branch resize)
open WhirHonestWorldReader (reader)
open WhirHonestStageSampler (Plan)
open WhirHonestStageFailure (Failure)
open WhirHonestRegisteredPlan (Member plan)
open WhirHonestRechain (Prefix)
open WhirOtp (Memory)
noncomputable section

section
variable (pr : Digest) (fuel : ℕ) (w : World)
    {p q r : ℕ} (cfg : Spec p r) (h : p = q)

def message (msg : Message (resize cfg h)) :
    Message (resize (reader cfg pr fuel w) h) := by
  subst q
  exact ⟨msg.head,msg.values,msg.cross,msg.middle,msg.suffix,msg.out,msg.rhs,msg.headLen,msg.midLen⟩

def stage (x : Plan (resize cfg h)) : Plan (resize (reader cfg pr fuel w) h) := by
  subst q
  exact ⟨x.src,x.head,x.middle,x.suffix,x.size,x.width⟩

theorem head (x : Plan (resize cfg h)) : (stage pr fuel w cfg h x).head = x.head := by
  subst q
  rfl

theorem values (x : Plan (resize cfg h)) : (stage pr fuel w cfg h x).src.v = x.src.v := by
  subst q
  rfl

theorem failure (x : Plan (resize cfg h)) (a : Memory) (world : World) :
    Failure pr fuel world _ a (stage pr fuel w cfg h x) ↔
    Failure pr fuel world _ a x := by
  subst q
  rfl

end
variable (pr : Digest) (fuel : ℕ) (w : World) {p r : ℕ} (cfg : Spec p r)
    {s : Setup} {n m : ℕ} {c : Chain s n m} {d : Data s}
    (width : p = d.shape.extra) (b : Branch c d (resize cfg width))

def branch : Branch c d (resize (reader cfg pr fuel w) width) := by
  subst p
  exact ⟨b.reg,message pr fuel w cfg rfl b.payload⟩

theorem compatible (fresh : Chain s n m) :
    Prefix (branch pr fuel w cfg width b) fresh ↔ Prefix b fresh := by
  subst p
  rfl

variable (x : Plan (resize cfg width)) (ok : Member b x.src.v)
include ok

theorem member : Member (branch pr fuel w cfg width b) (stage pr fuel w cfg width x).src.v := by
  subst p
  exact ok

theorem same (tail : Memory) :
    plan (branch pr fuel w cfg width b) (stage pr fuel w cfg width x).src.v tail
      (member pr fuel w cfg width b x ok) = plan b x.src.v tail ok := by
  subst p
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestReaderBranch
