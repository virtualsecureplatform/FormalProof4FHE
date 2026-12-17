module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeReplay

@[expose] public section
/-! Rebuild the PBS registry from a recovered job and stage log.
Only the final wire mode is left to the proof writer. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeRecover
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestQuerySchedule (Job fixed plan)
open WhirHonestCompleteInstalled (target)
open WhirHonestReaderTape (recorded messages)
open WhirHonestReaderFixed (recipe)
open WhirHonestRegistryPlacement (install)
open WhirHonestRegistryReplay (key)
open WhirHonestStageRegistry (payloads Ready)
open WhirHonestPackageSampler (assemble)
open WhirHonestCompiled (spec)
open WhirAuxFork (Parent)
noncomputable section

variable (u : Fixed) (j : Job u) (t : World)
local notation "v" => fixed u j
local notation "x" => plan u j
local notation "f" => WhirHonestReaderFixed.fixed t v
local notation "y" => recipe t v x

def rebuild (k : Digest) (w : World) : Fixed :=
  install f k (assemble (v).aux y (payloads (v).base.d (v).base.fuel (v).aux w y)) ⟨le_rfl,le_rfl⟩

def restore (z : Job u × World) := rebuild u z.1 z.2 z.1.key z.2

variable {S R : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S R q g)
    (l : WhirHonestLayout.Layout) (w : World)

theorem recovered (digest : j.key = key aux l u w)
    (ready : Ready u.base.d u.base.fuel u.aux w x) :
    restore u (j,recorded v x w) = target aux l u w j := by
  let tape := recorded v x w
  have eq := (messages v x w ready).2
  change rebuild u j tape j.key tape = rebuild u j tape (key aux l u w) w
  rw [digest]
  unfold rebuild
  exact congrArg (fun out => install (WhirHonestReaderFixed.fixed tape v) (key aux l u w)
    (assemble (v).aux (recipe tape v x) out) ⟨le_rfl,le_rfl⟩) eq.symm

theorem claims (z : Parent) :
    (spec (compiled (target aux l u w j)) z).claims =
      (spec (compiled (WhirHonestQuerySelector.installed aux l u w j)) z).claims := rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeRecover
