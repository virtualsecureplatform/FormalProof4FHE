module
public import FormalProof4FHE.HasteBoots.HayateJointEngineInitPositions

@[expose] public section
/-! The row counts collected at entry agree with the registered table plan. Both cases use the actual number of roots. -/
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

theorem roots_length : c.job.roots.len = p.count := List.length_ofFn

theorem stages_length : c.job.stages.len = c.u.claim.1.val.length := List.length_ofFn

theorem lift_count (mode : p.layout.lift = true) (h : c.admissible) :
    Deferred.Init.physical c.layout = c.info.counts := by
  have grouped : c.u.layouts.isSome = true := h.grouped.trans mode
  obtain ⟨ls,eq⟩ := Option.isSome_iff_exists.mp grouped
  have fit (j : Fin p.count) : (ls j).1.val = p.layout.rows j :=
    (h.layout ls eq j).1
  unfold Deferred.Init.physical layout
  rw [eq]
  change Deferred.Init.array _ (ofList liftRow (List.ofFn ls)).cell = counts p
  rw [Deferred.Init.array_ofList]
  have same : List.ofFn p.layout.rows = (List.ofFn ls).map (fun l => l.1.val) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext (fun j => (fit j).symm))
  rw [counts,same,Source.ofList_map]
  rfl

theorem plain_count (d : c.Dimensions) (cap : p.layout.cap = 1) :
    c.info.counts = Deferred.Init.ones c.job.roots.len := by
  have eq (j : Fin p.count) : p.layout.rows j = 1 := by
    have good : 0 < p.layout.rows j ∧ p.layout.rows j ≤ p.layout.cap := d.valid.sizes j
    omega
  change counts p = _
  rw [counts,funext eq,List.ofFn_const,c.roots_length]
  rfl

theorem explicit_mode : Deferred.Init.mode c.job.supplied c.info.explicit := by
  change Deferred.Init.mode c.suggested c.u.explicit
  unfold suggested
  cases c.u.explicit
  · exact ⟨0,_,rfl,rfl⟩
  exact ⟨1,_,rfl,rfl⟩

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
