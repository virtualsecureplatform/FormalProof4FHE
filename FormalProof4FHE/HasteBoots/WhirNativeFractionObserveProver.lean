module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObserveMask

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObserveProver
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirOtp (Memory)
open WhirAuxFork (Parent)
open WhirLogSelection (Case)
open WhirForkVerifier (Wire Output stage)
open WhirHonestCompiled (spec unchanged)
open WhirMultiplicity (publicData)
open WhirOodBinding (Auxiliary)
open WhirHonestChain (Nonces)
open WhirHonestStatement (Lookups)
open WhirPbsRelation (circuit)
open WhirGroundQueries (answer)
open WhirGroupSlots (fill empty)
open WhirHonestInstall (setup Accepted)
open WhirProofLoop (Proof)
open WhirContinuation (Trace)
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

open WhirNativeFractionObserveStable (Stable program vector constant stream octets)

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g)
    (c : Case) (parent : Parent) (a b d : Memory) (seed : Wire c.k)
    (v : ℕ → K) (ns : Nonces)

open WhirNativeFractionObserveStage (option)
open WhirHonestProver (throughEta generate)

theorem eta :
    Stable (fun w => answer (throughEta aux w c parent a b d seed v) w) := by
  let _ := c.nz
  exact (WhirNativeFractionObserveMask.generated c.d c.ctx (spec c)
    parent a b d seed c.fuel aux.first.w v).bind (g := fun p w => answer p w)
    (fun _ => program _)

theorem generated :
    Stable (fun w => WhirHonestProver.generate aux w c parent a b d seed v ns) := by
  unfold WhirHonestProver.generate
  apply option (eta aux c parent a b d seed v)
  intro fo
  apply option (WhirNativeFractionObserveChain.complete aux _ _)
  intro pt
  exact constant _

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObserveProver
