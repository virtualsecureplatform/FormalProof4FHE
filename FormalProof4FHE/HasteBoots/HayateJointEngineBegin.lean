module
public import FormalProof4FHE.HasteBoots.HayateJointEngineMachine

@[expose] public section
/-! Successful entry forces the checked vector lengths
and a successful begin. Failed guards cannot return Ok on any
backing register bank. -/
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

variable {out : Record} {goal : Prop}

def site (pc : ℕ) (live : Live Item) (h : Record := .initial) : Site Item Record :=
  ⟨pc,live,h⟩

theorem pre {a b d : Site Item Record} {test : Prop}
    (step : c.machine.leads a b) (next : Deferred.guard c.machine b test d) :
    Deferred.guard c.machine a test d :=
  ⟨fun h => step.trans (next.1 h),fun h => fail_before step (next.2 h)⟩

theorem passed_guard {a b : Site Item Record} {test : Prop}
    (g : Deferred.guard c.machine a test b)
    (next : test → c.machine.agrees b .absent out goal) :
    c.machine.agrees a .absent out (test ∧ goal) := by
  by_cases ok : test
  · exact ((g.1 ok).agree (next ok)).change (and_iff_right ok).symm
  exact (g.2 ok out).change (by simp [ok])

def atSize := site 22 (c.init.testing c.start (dim p))
def atDirectory := site 35 (c.init.sized c.start (dim p))
def atBranch := site 45 (c.ready.live c.start)

theorem start_step :
    c.machine.leads c.entry (site 2 ((15,passed c.beginOK (c.info.cell c.start))::
      c.job.main c.init.parent)) := by
  apply (begin_call c.service c.job Record.initial c.parentAt).pass (y :=
    (passed c.beginOK (c.info.cell c.start),c.init.parent,.initial))
  change c.setupCall c.beginArgs .initial = _
  rw [setupCall,checked_eq]

theorem loaded : c.machine.leads (site 8 (c.init.prepared c.start)) c.atSize := by
  have step := (whir c.service Record.initial c.start c.init).pass
    (y := (shapeAt (dim p) empty,.initial)) (by
      change c.read 4 [c.job.geometry] .initial = _
      rw [read,checked_eq])
  exact step.trans (summed c.service Record.initial c.start c.init (dim p) empty)

theorem begin_guard : Deferred.guard c.machine c.entry c.beginOK c.atSize := by
  apply c.pre c.start_step
  constructor
  · intro h
    rw [passed,ite_eq_left h]
    exact (prepared c.service Record.initial c.start c.init).trans c.loaded
  · intro h
    rw [passed,ite_eq_right h]
    exact begin_err c.service c.job Record.initial c.init.parent

theorem sizes_guard : Deferred.guard c.machine c.atSize c.lengths c.atDirectory := by
  rw [← c.lengths_iff]
  exact dimensions c.service Record.initial c.start c.init (dim p)

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
