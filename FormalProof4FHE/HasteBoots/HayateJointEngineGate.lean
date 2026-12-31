module
public import FormalProof4FHE.HasteBoots.HayateJointEngineBegin

@[expose] public section
/-! Resolve the submitted directory and exhaust the
layout and physical-row checks before the first scalar draw. -/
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

theorem resolve_step :
    c.machine.leads c.atDirectory (site 39 ((49,passed c.Resolved c.directory.cell)::
      c.init.sized c.start (dim p))) := by
  apply (Deferred.resolve c.service Record.initial c.start c.init (dim p)).pass
    (y := (passed c.Resolved c.directory.cell,.initial))
  change c.read 11 [c.job.directory,c.job.context,c.job.roots.cell,c.info.counts.cell]
    .initial = _
  rw [read,checked_eq]

theorem resolve_guard :
    Deferred.guard c.machine c.atDirectory c.Resolved c.atBranch := by
  apply c.pre c.resolve_step
  constructor
  · intro h
    rw [passed,ite_eq_left h]
    exact resolved c.service Record.initial c.start c.ready
  intro h
  rw [passed,ite_eq_right h]
  exact resolve_err c.service Record.initial c.start c.init (dim p)

def plainAt := site 61 (c.ready.live c.start)
def liftAt := site 77 (validated c.ready c.start c.layout 3 c.physical)

theorem plain_guard (mode : p.layout.lift = false) :
    Deferred.guard c.machine c.atBranch (c.pf.physical.val = []) c.plainAt := by
  rw [← c.no_rows]
  exact no_physical c.service c.ready Record.initial c.start
    (f := empty) (by change inner p = _; rw [inner,mode]; rfl)
    (by change c.layouts = _; rw [layouts,mode]; rfl)

theorem lift_step (mode : p.layout.lift = true) :
    c.machine.leads c.atBranch (site 69 ((106,passed c.admissible c.physical.cell)::
      liftState c.ready c.start c.layout 3)) := by
  have start := physical_rows c.service c.ready Record.initial c.start c.layout 3
    (f := liftFields) (by change inner p = _; rw [inner,mode]; rfl)
    (by change c.layouts = _; rw [layouts,mode]; rfl)
  apply start.pass (y := (passed c.admissible c.physical.cell,.initial))
  change c.read 19 c.physicalArgs .initial = _
  rw [read,fetch,checked_eq]

theorem lift_guard (mode : p.layout.lift = true) :
    Deferred.guard c.machine c.atBranch c.admissible c.liftAt := by
  apply c.pre (c.lift_step mode)
  constructor
  · intro h
    rw [passed,ite_eq_left h]
    exact lifted_rows c.service c.ready Record.initial c.start c.layout 3 c.physical
  intro h
  rw [passed,ite_eq_right h]
  exact physical_err c.service c.ready Record.initial c.start c.layout 3

def gate := (c.beginOK ∧ c.lengths) ∧ c.Resolved

theorem gate_guard : Deferred.guard c.machine c.entry c.gate c.atBranch :=
  (c.begin_guard.trans c.sizes_guard).trans c.resolve_guard

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
