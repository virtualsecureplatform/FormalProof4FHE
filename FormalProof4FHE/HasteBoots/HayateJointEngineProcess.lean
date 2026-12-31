module
public import FormalProof4FHE.HasteBoots.HayateJointEngineReturn

@[expose] public section
/-! Collect the successful calls of the two samplers
and the variable loop. The resulting path is derived from normal
execution, so its point and child state are never supplied as inputs. -/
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

theorem use_dependent {A : Type} {a : Site Item Record} {x : Option A} {next : A → Site Item Record}
    {out : Record} {good : ∀ y, x = some y → Prop}
    (step : sends c.machine a x next)
    (rest : ∀ y e, c.machine.agrees (next y) .absent out (good y e)) :
    c.machine.agrees a .absent out (∃ y, ∃ e, good y e) := by
  rcases x.eq_none_or_eq_some with eq | ⟨y,eq⟩
  ·
    apply (step.stop eq out).change
    exact ⟨False.elim,fun ⟨_,h,_⟩ => by rw [eq] at h; cases h⟩
  ·
    apply ((step.pass eq).agree (rest y eq)).change
    refine ⟨fun p => ⟨y,eq,p⟩,?_⟩
    rintro ⟨z,h,hz⟩
    cases Option.some.inj (eq.symm.trans h)
    exact hz

def process (g h : State) (a : Played) (eg : c.firstDraw = some g)
    (eh : c.secondDraw g = some h) (ea : c.draws h = some a) : c.Process :=
  ⟨g,h,eg,eh,a.point,a.next,a.readers,Engine.played ea⟩

theorem rebuilt (b : c.Process) : c.draws b.h = some (c.played b) :=
  plays b.rounds

def chain (d : c.Dimensions) (out : Record) :=
  ∃ g, ∃ eg : c.firstDraw = some g, ∃ h, ∃ eh : c.secondDraw g = some h,
    ∃ a, ∃ ea : c.draws h = some a, c.successful (c.process g h a eg eh ea) d out

theorem chained (d : c.Dimensions) (out : Record) :
    c.chain d out ↔ ∃ b : c.Process, c.successful b d out := by
  constructor
  · rintro ⟨g,eg,h,eh,a,ea,run⟩
    exact ⟨_,run⟩
  · rintro ⟨b,run⟩
    exact ⟨b.g,b.gs,b.h,b.rs,c.played b,c.rebuilt b,run⟩

theorem gamma_run (d : c.Dimensions) (ok : c.lengths) (out : Record) :
    c.machine.agrees c.preGamma .absent out (∃ b : c.Process, c.successful b d out) := by
  apply Code.agrees.change _ (c.chained d out)
  unfold chain
  apply c.use_dependent c.gamma_step
  intro g eg
  apply c.use_dependent (c.rho_step g)
  intro h eh
  apply (c.statement_step g h).agree
  apply c.use_dependent (c.draw_step g h)
  intro a ea
  exact c.checked (c.process g h a eg eh ea) d ok out

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
