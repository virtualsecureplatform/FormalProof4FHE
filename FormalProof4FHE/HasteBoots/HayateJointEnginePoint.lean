module
public import FormalProof4FHE.HasteBoots.HayateJointEngineStatement

@[expose] public section
/-! Run the submitted polynomials, write the point and
running claim, then pass the exact scalar vector to the weights helper. -/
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

variable (g h : State) (a : Played)

def draws (h : State) := play c.W 0 (resumeAt c.W h) c.pf.rounds.val

def totalAt := fold (c.claimAt g h) c.pf.rounds.val (a.point.map value)

def resultAt : Slot := .pair (pointOf a.point).cell (elem (c.totalAt g h a))

def writePoint : Slot × Slot × Record :=
  (c.resultAt g h a,c.here a.next,.initial)

def atWeights :=
  site 81 (pointReturned c.ready (c.statementAt g h) (c.here a.next) (c.resultAt g h a))

theorem draw_step :
    sends c.machine (c.pointAt g h) (c.draws h) (c.atWeights g h) := by
  have step := verify_point c.service c.ready Record.initial (c.here (resumeAt c.W h))
    (c.statementAt g h)
  apply c.invoke step (c.writePoint g h)
  change checked [c.job.rounds.cell] [c.job.rounds.cell] _ = _
  rw [checked_eq]
  rfl

def boundWeights := weights c.stages (fieldOf g) (a.point.map value)

def atTerminal :=
  site 99 (Deferred.weighted c.ready (c.here a.next) (pointOf a.point) (c.terms h)
    (elem (c.totalAt g h a)) (c.boundWeights g a))

theorem weights_call :
    c.read 26 [c.job.geometry,c.job.stages.cell,c.info.queries.cell,elem (fieldOf g),
      (pointOf a.point).cell,.word (lowAt p),.word (dim p)] .initial =
      some (Deferred.ok (c.boundWeights g a).cell,.initial) := by
  rw [read,elem,compute,checked_eq,pointOf,collect_eq]
  rfl

theorem weight_step : c.machine.leads (c.atWeights g h a) (c.atTerminal g h a) := by
  let t := c.here a.next
  let z := pointOf a.point
  let sum := elem (c.totalAt g h a)
  let weights := c.boundWeights g a
  have flow := sparse_weights c.service c.ready Record.initial t (c.statementAt g h) z sum
  have step := flow.pass (y := (Deferred.ok weights.cell,Record.initial))
    (by exact c.weights_call g a)
  exact step.trans (weights_ok c.service c.ready Record.initial t (c.statementAt g h) z
    sum weights)

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
