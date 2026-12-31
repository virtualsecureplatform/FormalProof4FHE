module
public import FormalProof4FHE.HasteBoots.HayateJointEngineRho

@[expose] public section
/-! Join the two branches at verify_point with their
ordered support, running sum and correct low dimension. -/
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

variable (g h : State)

theorem plain_sum :
    c.read 20 [c.job.stages.cell,c.info.values.cell,elem (fieldOf g),
      elem (fieldOf h),.word 8] .initial =
      some (.pair (c.terms h).cell (elem (c.claimAt g h)),.initial) := by
  change checked [c.job.stages.cell,c.info.values.cell]
    [c.job.stages.cell,c.info.values.cell] _ = _
  rw [checked_eq]
  rfl

theorem lift_sum :
    c.read 28 [c.job.stages.cell,c.layout.cell,c.physical.cell,.word 8,
      elem (fieldOf g),elem (fieldOf h)] .initial =
      some (.pair (c.terms h).cell (elem (c.claimAt g h)),.initial) := by
  change checked [c.job.stages.cell,c.layout.cell,c.physical.cell]
    [c.job.stages.cell,c.layout.cell,c.physical.cell] _ = _
  rw [checked_eq]
  rfl


theorem from_plain (mode : p.layout.lift = false) :
    c.machine.leads (c.postRho g h) (c.pointAt g h) := by
  let s := c.here (resumeAt c.W h)
  have flow := plain_statement c.service c.ready Record.initial s
    (elem (fieldOf g)) (elem (fieldOf h))
  have step := flow.pass (y := (Cell.pair (c.terms h).cell (elem (c.claimAt g h)),Record.initial))
    (by exact c.plain_sum g h)
  have endp := plain_enter c.service c.ready Record.initial s
    (elem (fieldOf g)) (c.terms h) (elem (c.claimAt g h))
  simp only [postRho,pointAt,statementAt,lowAt,mode,Bool.false_eq_true,↓reduceIte]
  exact step.trans endp

theorem from_lift (mode : p.layout.lift = true) :
    c.machine.leads (c.postRho g h) (c.pointAt g h) := by
  let s := c.here (resumeAt c.W h)
  have flow := lift_statement c.service c.ready Record.initial s c.layout 3 c.physical
    (elem (fieldOf g)) (elem (fieldOf h))
  have step := flow.pass (y := (Cell.pair (c.terms h).cell (elem (c.claimAt g h)),Record.initial))
    (by exact c.lift_sum g h)
  have endp := lift_enter c.service c.ready Record.initial s 3
    (elem (fieldOf g)) (c.terms h) (elem (c.claimAt g h))
  simp only [postRho,pointAt,statementAt,lowAt,mode,↓reduceIte]
  exact step.trans endp

theorem statement_step : c.machine.leads (c.postRho g h) (c.pointAt g h) := by
  cases mode : p.layout.lift with
  | false => exact c.from_plain g h mode
  | true => exact c.from_lift g h mode

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
