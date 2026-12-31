module
public import FormalProof4FHE.HasteBoots.HayateJointEngineResolveTrace

@[expose] public section
/-! Exhibit the complete packing invariant for every valid slot layout. Using the trace interface cannot exclude an otherwise accepted directory. -/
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

open Directory (Group owner height layout width rep)
open WhirTableSlots (Valid count)
open HayateRustGroups (Packed Prefix)
namespace Index
variable (a : Tables t) (ok : WhirTableSlots.Valid a cap) (fit : cap < 2^64) (g : Group a)

theorem seen : HayateRustGroups.seen a t = WhirTableSlots.order a := by
  rw [HayateRustGroups.seen,List.take_of_length_le (by simp)]
  rfl

theorem spent : HayateRustGroups.cost (indices a ok) = t := by
  have eq : (∑ g, WhirTableSlots.count a (rep a g)) = t := by
    simpa only [Fintype.card_sigma,Fintype.card_fin,Directory.Group,Directory.Slot] using
      Fintype.card_congr (Directory.slots a ok)
  simpa only [HayateRustGroups.cost,indices,entry,List.map_ofFn,Function.comp_def,
    List.length_ofFn,List.sum_ofFn] using eq

theorem covered (j : Fin t) :
    ∃ (k : ℕ) (x : HayateRustGroups.Group),
      (WhirTableSlots.order a)[k]? = some (WhirTableSlots.key a j) ∧
      (indices a ok)[k]? = some x ∧ x.1 = (a.desc j).tree ∧
      x.2.length = WhirTableSlots.count a j ∧
      x.2[WhirTableSlots.slot a j]? = some j.val := by
  obtain ⟨⟨g,s⟩,rfl⟩ := (Directory.owner_bijective a ok).2 j
  have pos := Directory.owner_group a ok ⟨g,s⟩
  have key := (Directory.group_key a (owner a ok ⟨g,s⟩)).symm
  rw [pos] at key
  refine ⟨g.val,entry a ok g,?_,?_,(Directory.owner_tree a ok ⟨g,s⟩).symm,?_,?_⟩
  · rw [List.getElem?_eq_getElem g.isLt,key]
    rfl
  · rw [indices,List.getElem?_ofFn,dite_eq_left g.isLt]
  · change (List.ofFn _).length = _
    rw [List.length_ofFn]
    exact ok.agree _ _ ((Directory.key_rep a g).trans key.symm)
  · rw [Directory.owner_slot]
    simp only [entry,List.getElem?_ofFn,dite_eq_left s.isLt]

theorem canonical : Prefix a t 0 (indices a ok) := by
  constructor
  · rw [seen,indices,List.length_ofFn]
  · rw [spent,Nat.add_zero]
  · rw [seen]
    exact fun j _ => covered a ok j

end Index

end Resolution

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
