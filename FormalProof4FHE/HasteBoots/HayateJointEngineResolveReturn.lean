module
public import FormalProof4FHE.HasteBoots.HayateJointEngineResolveTraverse

@[expose] public section
/-! Compose the outer body with group collection. A successful shared insertion trace fixes the order and leaves only the specified commitment comparisons. -/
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

open HayateRustUllbc
open WhirMultiProof (Raw)
open WhirTableSlots (Tables)
namespace Resolution
variable (H : Wire.Hash) {t i m : ℕ}

open HayateRustGroups (Packed)
namespace Outer
variable (x : Args) (out : Option Packed) (gs : Packed)
variable (ys : List ℕ) (i v : ℕ)

theorem collect (z : Slot) (eq : Index.collect H (capture x ys).cell (Index.list gs).cell = some z) :
    (code H x (some gs)).agrees (iterator x gs ys) z () True := by
  refine (Code.ends (ans := z) (out := ()) 3 ?_).change (by simp)
  intro b
  let c := code H x (some gs)
  let s := iterator x gs ys
  let m := c.before s b 0 46
  have go : c.run s b 1 = .atBlock 48 (m.write 0 z) := by
    refine Code.call (id := 93) (args := [.pair (capture x ys).cell (Index.list gs).cell])
      0 46 rfl rfl ?_
    change (Index.collect H (capture x ys).cell (Index.list gs).cell).map (fun v => (v,m)) = _
    rw [eq]
    rfl
  unfold Code.run at go ⊢
  rw [Machine.run,Machine.run,go]
  rfl

theorem result (a : Tables t) (ok : WhirTableSlots.Valid a cap) (fit : cap < 2^64)
    (same : x.trees.len = t) (ctx : x.ctx = a.ctx)
    (roots : x.roots = ofList root (List.ofFn a.commit)) (counts : x.counts = integers (List.ofFn a.rows))
    (limit : t < 2^64) (bound : ∑ i, a.rows i < 2^64) :
    run H x (some (Index.indices a ok)) =
      some (if Directory.resolve a ok fit H then
        Deferred.ok (Context.groups (Directory.layout a ok)).cell else wrong) := by
  have load : capture x (List.ofFn a.rows) = Index.capture a := by
    rw [capture,ctx,counts,roots]
    rfl
  have first : x.trees.len = x.roots.len := by rw [same,roots]; exact List.length_ofFn.symm
  have second : x.roots.len = x.counts.len := by rw [← first,same,counts]; exact List.length_ofFn.symm
  have go := offsets H x (Index.indices a ok) (List.ofFn a.rows) first second counts
    (by rw [List.length_ofFn]; exact limit) (by rw [List.sum_ofFn]; exact bound)
  have endp := Index.success H a ok fit limit
  rw [← load] at endp
  rw [run,Code.reached ((go.trans (map H x _ _)).agree (collect H x _ _ _ endp))]
  rfl

theorem by_trace (a : Tables t) (ok : WhirTableSlots.Valid a cap) (fit : cap < 2^64)
    (same : x.trees.len = t) (ctx : x.ctx = a.ctx)
    (roots : x.roots = ofList root (List.ofFn a.commit)) (counts : x.counts = integers (List.ofFn a.rows))
    (limit : t < 2^64) (bound : ∑ i, a.rows i < 2^64)
    {left : ℕ} (trace : HayateRustGroups.Prefix a t left gs) :
    run H x (some gs) =
      some (if Directory.resolve a ok fit H then
        Deferred.ok (Context.groups (Directory.layout a ok)).cell else wrong) := by
  rw [Index.packed a ok trace,result H x a ok fit same ctx roots counts limit bound]

end Outer

end Resolution

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
