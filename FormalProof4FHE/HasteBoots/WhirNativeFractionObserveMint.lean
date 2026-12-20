module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObserveParent

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObserveMint
open InputIndexedOracle NativeTranscript
open WhirLogSelection (Case)
open WhirHonestLayout (Layout)
open WhirHonestHeader (Header finish)
open WhirHonestParent (seed)
open WhirHonestCompleteMine (mine Produced)
open WhirHonestCompleteResponse (config rows response)
open WhirHonestCompiled (spec)
open WhirHonestProver (generate)
open WhirHonestStreamProfile (profile)
open WhirHonestNativeMaskAccept (Answer)
open WhirStageReader (stages)
open WhirRootRegistration (packets)
open WhirForkPath (Public)
open WhirForkVerifier (Wire)
open WhirGoldFour (K)
open WhirOtp (Memory)
open WhirGroundQueries (answer)
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

open WhirNativeFractionObserveStable (Stable program vector constant stream octets)

variable (c : Case) (ref : Public c.n c.m c.k) (l : Layout) (h : Header)
    (a b d : Memory) (v : ℕ → K)

open WhirNativeFractionObserveParent (attached initial)
open WhirNativeFractionObserveStage (option answered)
open WhirHonestChain (Nonces)
open WhirHonestNativeMaskMint (proof)
local notation "Machine" => config c ref

theorem complete (ns : Nonces) : Stable (fun w => WhirHonestProver.generate Machine w c
    (finish Machine l w c h a b d) a b d (seed Machine l w c a b d) v ns) := by
  have held : Stable (fun w => finish Machine l w c h a b d) :=
    attached Machine l c h.start a b d
  exact (held.both (initial Machine l c a b d)).bind
    (g := fun x w => WhirHonestProver.generate Machine w c x.1 a b d x.2 v ns)
    (fun x => WhirNativeFractionObserveProver.generated Machine c x.1 a b d x.2 v ns)

theorem minted : Stable (proof c ref l h a b d v) := by
  unfold proof
  refine option (answered (mine Machine l c h a b d v)) ?_
  intro ns
  refine option (complete c ref l h a b d v ns) ?_
  intro result
  exact constant _

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObserveMint
