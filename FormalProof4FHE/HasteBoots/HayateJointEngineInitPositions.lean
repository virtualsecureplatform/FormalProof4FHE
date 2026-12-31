module
public import FormalProof4FHE.HasteBoots.HayateJointEngineInitLists

@[expose] public section
/-! Nonempty, bounded and distinct stage tables satisfy the exact position checks. The upper length bound follows from distinctness. -/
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

theorem ids_eq (v : Vec Usize) : Deferred.Init.indexes (ints v).cell = v.val.map Fin.val := by
  unfold Deferred.Init.indexes ints items
  rw [Source.collect_ofList]
  rfl

theorem ids_fit (v : Vec Usize) (n : ℕ) (nz : 0 < v.val.length)
    (uniq : v.val.Nodup) (bound : ∀ j : Fin v.val.length, v.val[j.val].val < n) :
    Deferred.Init.positions (ints v).cell n := by
  have sub : v.val.map Fin.val ⊆ List.range n := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    obtain ⟨k,lt,e⟩ := List.getElem_of_mem hj
    rw [List.mem_range,←e]
    exact bound ⟨k,lt⟩
  have no := uniq.map Fin.val_injective
  have len := no.length_le_of_subset sub
  rw [List.length_range] at len
  unfold Deferred.Init.positions
  rw [ids_eq]
  exact ⟨by simpa using nz,len,no,fun _ h => List.mem_range.mp (sub h)⟩

theorem stage_order (h : c.admissible) : Deferred.Init.wellPlaced c.job := by
  intro i
  let j : HayateDeferredStages.Slot c.input :=
    ⟨i.val,by simpa only [job,ofList,List.length_ofFn] using i.isLt⟩
  have found : c.job.stages.get i = c.stageAt j := by
    apply ofList_get id (List.ofFn c.stageAt) (y := c.stageAt j)
    have lt : i.val < (List.ofFn c.stageAt).length := i.isLt
    rw [List.getElem?_eq_getElem lt,List.getElem_ofFn]
  have sizes : c.job.roots.len = p.count := List.length_ofFn
  rw [found,sizes]
  refine ⟨_,ints (sub c.u.claim.1 j.val),rfl,rfl,?_⟩
  have lj : j.val < c.u.claim.1.val.length := j.isLt
  rw [sub,at_index _ _ _ lj]
  exact ids_fit _ _ (h.stage j).nonempty (h.stage j).unique (h.stage j).bounded

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
