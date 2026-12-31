module
public import FormalProof4FHE.HasteBoots.HayateJointEngineGamma

@[expose] public section
/-! Track the literal label selected by each branch of
the second draw and the two challenge registers of the statement. -/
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

def postRho (g h : State) :=
  let t := resumeAt c.W h
  if p.layout.lift then site 93 ((142,elem (fieldOf h))::(130,elem (fieldOf g))::c.layer t)
  else site 66 ((79,elem (fieldOf h))::(75,elem (fieldOf g))::c.ready.live (c.here t))

theorem second_step (g : State) (l : String) (eq : l = rhoLabel p.layout.lift) :
    c.write 18 (c.here (resumeAt c.W g)) [Deferred.label l] .initial =
      (c.secondDraw g).map c.drawResult := by
  rw [eq,here,write,checked_eq]
  rfl

theorem rho_step (g : State) :
    sends c.machine (c.postGamma g) (c.secondDraw g) (c.postRho g) := by
  cases mode : p.layout.lift with
  | false =>
    have flow := plain_rho c.service c.ready Record.initial
      (c.here (resumeAt c.W g)) (elem (fieldOf g))
    have step := c.invoke flow c.drawResult
      (c.second_step g plainLabel (by rw [mode]; rfl))
    unfold postGamma postRho
    rw [mode]
    exact step
  | true =>
    have flow := lift_rho c.service c.ready Record.initial (c.here (resumeAt c.W g))
      c.layout 3 c.physical (elem (fieldOf g))
    have step := c.invoke flow c.drawResult
      (c.second_step g liftLabel (by rw [mode]; rfl))
    unfold postGamma postRho
    rw [mode]
    exact step

def claimAt (g h : State) := initial c.stages (fieldOf g) (fieldOf h)
def terms (h : State) := support c.stages (fieldOf h)

def statementAt (g h : State) : Deferred.Statement Item :=
  ⟨elem (fieldOf g),c.terms h,elem (c.claimAt g h),lowAt p⟩

def pointAt (g h : State) :=
  site 76 (pointState c.ready (c.statementAt g h) (c.here (resumeAt c.W h)))

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
