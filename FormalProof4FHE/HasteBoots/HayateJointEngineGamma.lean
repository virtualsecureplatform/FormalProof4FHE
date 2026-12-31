module
public import FormalProof4FHE.HasteBoots.HayateJointEngineGate

@[expose] public section
/-! The plain and lifted gamma branches converge on
the same sampler interface. Preserve both successful states and
nontermination of a field draw. -/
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

theorem invoke {A B : Type} {a : Site Item Record} {op : Option B} {next : B → Site Item Record}
    {run : Option A} (step : sends c.machine a op next) (convertOut : A → B)
    (eq : op = run.map convertOut) :
    sends c.machine a run (fun x => next (convertOut x)) := by
  constructor
  · intro x h
    exact step.pass (eq.trans (by rw [h]; rfl))
  · intro h
    exact step.stop (eq.trans (by rw [h]; rfl))

theorem use_call {A : Type} {a : Site Item Record} {x : Option A} {next : A → Site Item Record}
    {out : Record} {good : A → Prop}
    (step : sends c.machine a x next)
    (rest : ∀ y, x = some y → c.machine.agrees (next y) .absent out (good y)) :
    c.machine.agrees a .absent out (∃ y, x = some y ∧ good y) := by
  cases eq : x with
  | none => exact (step.stop eq out).change (by simp)
  | some y => exact ((step.pass eq).agree (rest y eq)).change (by simp)

def preGamma := if p.layout.lift then c.liftAt else c.plainAt
def firstDraw := sample c.W (issued c.W c.u c.pf c.parent) gammaLabel
def secondDraw (z : State) := sample c.W (resumeAt c.W z) (rhoLabel p.layout.lift)
def drawResult (z : State) : Slot × Slot × Record :=
  (elem (fieldOf z),c.here (resumeAt c.W z),.initial)

def layer (s : Transcript) :=
  validated c.ready (c.here s) c.layout 3 c.physical

def postGamma (z : State) :=
  let t := resumeAt c.W z
  if p.layout.lift then site 91 ((130,elem (fieldOf z))::c.layer t)
  else site 64 ((75,elem (fieldOf z))::c.ready.live (c.here t))

theorem gamma_step : sends c.machine c.preGamma c.firstDraw c.postGamma := by
  cases mode : p.layout.lift with
  | false =>
    have flow := plain_gamma c.service c.ready Record.initial c.start
    have step := c.invoke (run := c.firstDraw) flow c.drawResult (by
      change c.write 16 c.start [c.job.stages.cell] .initial = _
      change checked [c.job.stages.cell] [c.job.stages.cell] _ = _
      rw [checked_eq]; rfl)
    unfold preGamma postGamma
    rw [mode]
    exact step
  | true =>
    have flow := lift_gamma c.service c.ready Record.initial c.start c.layout 3 c.physical
    have step := c.invoke (run := c.firstDraw) flow c.drawResult (by
      change c.write 25 c.start c.gammaArgs .initial = _
      change checked c.gammaArgs c.gammaArgs _ = _
      rw [checked_eq]; rfl)
    unfold preGamma postGamma
    rw [mode]
    exact step

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
