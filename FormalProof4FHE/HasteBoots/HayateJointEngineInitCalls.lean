module
public import FormalProof4FHE.HasteBoots.HayateJointEngineInitData

@[expose] public section
/-! Replace the outer call at declaration 1 with a nested execution of Parameters::begin. The equality holds for every invocation and receiver bank. -/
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

open HayateDeferredLayout (sub at_index)
open NativeUsizeMessage (Usize)
open HayateDeferredStages (Good count tables queries original)

def callBegin (args : List Slot) (h : Record) : Write :=
  Engine.checked args c.beginArgs (((Deferred.Init.run c.hooks).normal
    (Deferred.Init.entry c.job c.parentAt)).map fun z => (z.1,z.2,h))

def modify (id : ℕ) (receiver : Slot) (args : List Slot) (h : Record) : Write :=
  if id = 1 then c.callBegin (receiver::args) h else c.write id receiver args h

def sourceBegin : Service Item Record := ⟨empty,c.read,c.modify⟩

def viaBegin (t : Cursor) (s y : Transcript) :=
  (Deferred.program c.sourceBegin).attempts c.entry (fun _ => .empty) .absent (.returned t s y)

theorem begin_eq (ok : c.Prepared) : c.callBegin = c.setupCall := by
  funext args h
  rw [callBegin,setupCall,c.init_return ok,passed,ite_eq_left ok.initial]
  rfl

theorem modify_eq (ok : c.Prepared) : c.modify = c.write := by
  funext id receiver args h
  rw [modify,c.begin_eq ok]
  split
  · subst id
    rfl
  rfl

theorem sourceBegin_eq (ok : c.Prepared) : c.sourceBegin = c.service := by
  rw [sourceBegin,c.modify_eq ok]
  rfl

theorem via_iff (ok : c.Prepared) (t : Cursor) (s y : Transcript) :
    c.viaBegin t s y ↔ c.accepts t s y := by
  rw [viaBegin,c.sourceBegin_eq ok]
  rfl

theorem begin_iff (profile : c.InputMode) (t : Cursor) (s y : Transcript) :
    (c.Prepared ∧ c.viaBegin t s y) ↔ c.accepts t s y := by
  refine ⟨fun h => (c.via_iff h.1 ..).mp h.2,fun pass => ?_⟩
  have ready := c.prepared_of profile ((c.accepts_iff ..).mp pass).1
  exact ⟨ready,(c.via_iff ready ..).mpr pass⟩

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
