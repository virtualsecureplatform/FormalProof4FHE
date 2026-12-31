module
public import FormalProof4FHE.HasteBoots.HayateJointEngineInitHooks

@[expose] public section
/-! Prove the entry-machine premises using the original stage vectors and receiver. These facts determine all six fields of Pending. -/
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

variable (h : c.Prepared)
include h

theorem opening : Deferred.Init.opening c.hooks c.job c.parentAt := by
  refine ⟨rfl,?_,?_,h.initial.2.2.1⟩
  · rw [c.roots_length]
    exact h.initial.1
  rw [c.stages_length]
  exact h.initial.2.1

theorem initial_shape : Deferred.Init.shape c.hooks c.job c.info := by
  cases mode : p.layout.lift with
  | false =>
    refine Or.inl ⟨?_,?_,?_,h.switching mode⟩
    · change inner p = _
      rw [inner,mode]
      rfl
    · change c.suggested = _
      rw [suggested,(h.initial.2.2.2 mode).1]
      rfl
    change c.layouts = _
    rw [layouts,mode]
    rfl
  | true =>
    refine Or.inr ⟨3,liftFields,c.layout,?_,?_,?_,(h.lifted mode).2.symm⟩
    · change inner p = _
      rw [inner,mode]
      rfl
    · have eq : c.job.supplied = .present c.layout.cell := by
        change c.suggested = _
        rw [suggested,(h.lifted mode).1]
        rfl
      rw [eq]
      rfl
    change c.layouts = _
    rw [layouts,mode]
    rfl

theorem data : Deferred.Init.Data c.hooks c.job c.parentAt c.info c.init.parent c.start := by
  refine ⟨c.opening h,?_,h.order,?_,c.initial_shape h,c.explicit_mode,c.fork_eq⟩
  · have read : Deferred.Init.columns 1 c.job.stages.cell = c.info.queries :=
      c.project_list c.u.claim.2.1 (fun xs => (questions xs).cell) h.queries 1 (fun _ => rfl)
    exact congrArg (fun a => Deferred.ok (Slice.cell a)) read
  have read : Deferred.Init.columns 2 c.job.stages.cell = c.info.values :=
    c.project_list c.u.claim.2.2 (fun xs => (lanes xs).cell) h.values 2 (fun _ => rfl)
  exact congrArg (fun a => Deferred.ok (Slice.cell a)) read

theorem init_return :
    (Deferred.Init.run c.hooks).normal (Deferred.Init.entry c.job c.parentAt) =
      some (Deferred.ok (c.info.cell c.start),c.init.parent) :=
  Deferred.Init.normal (c.data h)

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
