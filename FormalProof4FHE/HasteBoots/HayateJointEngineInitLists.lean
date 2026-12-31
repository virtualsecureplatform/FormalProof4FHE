module
public import FormalProof4FHE.HasteBoots.HayateJointEngineComplete
public import FormalProof4FHE.HasteBoots.HayateJointDeferredInitResult

@[expose] public section
/-! Read the three columns of the typed Rust stage array. Each projection recovers the corresponding entire vector in the parent message. -/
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

theorem project_list {A : Type} (v : Vec (Vec A)) (g : Vec A → Slot)
    (size : v.val.length = count c.input) (i : ℕ)
    (read : ∀ j, (c.stageAt j).field i = g (sub v j.val)) :
    Deferred.Init.columns i c.job.stages.cell = items g v := by
  change Deferred.Init.array _ (ofList id (List.ofFn c.stageAt)).cell = _
  rw [Deferred.Init.array_ofList]
  have eq : ((fun y : Slot => y.field i) ∘ id) ∘ c.stageAt =
      fun j => g (sub v j.val) := funext read
  have list : (List.ofFn c.stageAt).map ((fun y : Slot => y.field i) ∘ id) = v.val.map g := by
    rw [List.map_ofFn,eq]
    refine List.ext_getElem (by simp only [List.length_ofFn,List.length_map,size]) ?_
    intro j _ le
    rw [List.getElem_ofFn,List.getElem_map]
    exact congrArg g (at_index v j _ (by simpa only [List.length_map] using le))
  have out := congrArg (ofList id) list
  rw [Source.ofList_map,Source.ofList_map] at out
  exact out

theorem index_sets : Deferred.Init.indexSets c.job =
    items (fun ids => (ints ids).cell) c.u.claim.1 :=
  c.project_list c.u.claim.1 (fun ids => (ints ids).cell) rfl 0 (fun _ => rfl)

theorem canonical (h : c.admissible) :
    Deferred.Init.columns 1 c.job.stages.cell = c.info.queries :=
  c.project_list c.u.claim.2.1 (fun xs => (Engine.questions xs).cell) h.questions 1 (fun _ => rfl)

theorem responses (h : c.admissible) :
    Deferred.Init.columns 2 c.job.stages.cell = c.info.values :=
  c.project_list c.u.claim.2.2 (fun xs => (lanes xs).cell) h.values 2 (fun _ => rfl)

theorem root_ids :
    Deferred.Init.treeIds c.job = ofList bytes64 (List.ofFn p.layout.commit) := by
  change Deferred.Init.array _ (ofList root (List.ofFn p.layout.commit)).cell = _
  rw [Deferred.Init.array_ofList]
  rfl

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
