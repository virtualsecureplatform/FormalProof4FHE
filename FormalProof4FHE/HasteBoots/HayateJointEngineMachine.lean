module
public import FormalProof4FHE.HasteBoots.HayateJointEngineReading

@[expose] public section
/-! Mutable transcript operations of verify_deferred.
The sampler runs on the submitted coefficient sequence. There is
no point, initial claim, or expected terminal value in the context. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open HayateSwitch.Source
open Wire Wire.Replay
open InputIndexedOracle (World)
open NativeTranscript (Transcript utf8)
open HayateReadRows (Plan)
open HayateRustChannel (Reader reply)
open HayateRustBatch (channel)
open NativeFieldVector (State)
open HayateDeferredOrder (Stage Stages)
open WhirProofBytes (Vec)
open Library Library.Deferred
set_option maxRecDepth 36000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1024

namespace NativeBatch.Engine

variable {r n j cap : ℕ} {w : Fin 1024} {p : HayateReadRows.Plan r}
    {pf : Vectors.Proof} {u : Input p} {W : World} {s t parent : Transcript}
    {ps : List (Sextic × Sextic)} {xs : List Reader} {as : List Sextic}

namespace Context
variable (c : Context p)

def beginArgs :=
  [c.parentAt,c.job.params,c.job.roots.cell,c.job.stages.cell,c.job.supplied]

def gammaArgs :=
  [c.job.stages.cell,.flag c.u.explicit,c.layout.cell,c.physical.cell]

def setupCall (args : List Slot) (h : Record) : Write :=
  checked args c.beginArgs (some
    (passed c.beginOK (c.info.cell c.start),c.init.parent,h))

def write : ℕ → Slot → List Slot → Record → Write
  | 1,receiver,args,h => c.setupCall (receiver::args) h
  | 16,.custom (.child owner s),args,h => checked args [c.job.stages.cell]
      (sampleAt c.W (prepare c.u c.pf s) gammaLabel owner h)
  | 25,.custom (.child owner s),args,h => checked args c.gammaArgs
      (sampleAt c.W (prepare c.u c.pf s) gammaLabel owner h)
  | 18,.custom (.child owner s),args,h =>
    let l := rhoLabel p.layout.lift
    checked args [Deferred.label l] (sampleAt c.W s l owner h)
  | 23,.custom (.child owner s),[.custom (.field sum),ps],h =>
    checked [ps] [c.job.rounds.cell] (iterate c.W s c.pf.rounds.val sum owner h)
  | 36,.custom (.child owner s),[d,x,ys],_ =>
    checked [d,ys] [c.job.directory,c.job.targets.cell] (c.resume owner s x)
  | 42,.custom (.parent s),[.custom (.child owner t),.custom (.digest d)],.verified e =>
    c.close s t owner d e
  | _,_,_,_ => none

def service : Service Item Record := ⟨empty,c.read,c.write⟩

def machine := Deferred.program c.service
def entry := c.job.entry c.parentAt Record.initial

def accepts (t : Cursor) (parent child : Transcript) :=
  c.machine.attempts c.entry (fun _ => .empty) .absent (.returned t parent child)

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
