module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskTrace
public import FormalProof4FHE.HasteBoots.WhirHonestNativeRecover

@[expose] public section
/-! Compute the final draw and nonce programs from the job and the recorded stage tape. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskRestore
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestQuerySchedule (Job fixed plan)
open WhirHonestReaderTape (recorded messages)
open WhirHonestReaderFixed (recipe)
open WhirHonestRegistryPlacement (install)
open WhirHonestRegistryReplay (key)
open WhirHonestStageRegistry (payloads Ready)
open WhirHonestPackageSampler (assemble left right Pair)
open WhirHonestCompiledFields (br ks)
open WhirHonestNativeMaskTrace (Programs bundle programs)
open WhirHonestLayout (standalone)
open WhirHonestHeader (Header)
open WhirHonestCompleteResponse (config)
open WhirForkPath (Public)
open WhirGoldFour (K)
noncomputable section

variable (u : Fixed) (j : Job u) (t : World) (ref : Public u.base.n u.base.m u.base.k)
    (h : Header) (v : ℕ → K)
local notation "F" => fixed u j
local notation "X" => recipe t F (plan u j)
local notation "A" => config u.base ref

def fromPair (k : Digest) (out : Pair X) : Programs u.base.n u.base.m u.base.k :=
  let q := install (WhirHonestReaderFixed.fixed t F) k (assemble u.aux X out) ⟨le_rfl,le_rfl⟩
  bundle (compiled q) ref h u.aux (br q (left X)) (ks q (right X)) v

def restore : Programs u.base.n u.base.m u.base.k :=
  fromPair u j t ref h v j.key (payloads u.base.d u.base.fuel u.aux t X)

variable (w : World)
local notation "T" => recorded F (plan u j) w

theorem restored (digest : j.key = key A standalone u w)
    (ready : Ready u.base.d u.base.fuel u.aux w (plan u j)) :
    restore u j T ref h v = programs w u j ref h v := by
  have eq := (messages F (plan u j) w ready).2
  unfold restore
  rw [digest]
  exact congrArg (fromPair u j T ref h v (key A standalone u w)) eq.symm
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskRestore
