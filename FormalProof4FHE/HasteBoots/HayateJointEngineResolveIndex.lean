module
public import FormalProof4FHE.HasteBoots.HayateJointEngineResolveOffsets

@[expose] public section
/-! Instantiate the resolver with the actual group order. A completed shared Rust insertion trace determines the entire packed list, including repeated singleton trees. -/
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

def capture : Capture where
  counts := integers (List.ofFn a.rows)
  ctx := a.ctx
  roots := ofList root (List.ofFn a.commit)
  offsets := integers (partials (List.ofFn a.rows))

def select : Selection (count a (rep a g)) where
  tree := (layout a ok).root g
  table s := (owner a ok ⟨g,s⟩).val
  counts s := ⟨height a ok g s,(ok.sizes _).2.trans_lt fit⟩
  commit s := a.commit (owner a ok ⟨g,s⟩)
  slot s := (a.desc (owner a ok ⟨g,s⟩)).slot
  offset s := WhirTableRows.offset a.rows (owner a ok ⟨g,s⟩)
  position s := Directory.owner_slot a ok ⟨g,s⟩

def entry : HayateRustGroups.Group :=
  ((layout a ok).root g,List.ofFn fun s => (owner a ok ⟨g,s⟩).val)

def indices : Packed := List.ofFn (entry a ok)

theorem rep_index : WhirTableSlots.index a (rep a g) = g.val := by
  have nd : (WhirTableSlots.order a).Nodup := by
    simp [WhirTableSlots.order,List.nodup_dedup]
  have eq := nd.get_inj_iff.mp ((Directory.group_key a (rep a g)).trans
    (Directory.key_rep a g))
  exact congrArg Fin.val eq

theorem packed {gs : Packed} {left : ℕ} (trace : Prefix a t left gs) :
    gs = indices a ok := by
  apply List.ext_getElem
  · rw [indices,List.length_ofFn]
    exact trace.size
  intro i hi hj
  let x : Group a := ⟨i,by simpa [indices] using hj⟩
  have eq := trace.packed ok (rep a x)
  rw [rep_index] at eq
  simp only [indices,List.getElem_ofFn]
  exact (List.getElem?_eq_some_iff.mp eq).choose_spec

theorem read {X : Type} (put : X → Slot) (f : Fin t → X) (j : Fin t) :
    (ofList put (List.ofFn f)).get j.val = put (f j) := by
  apply ofList_get
  rw [List.getElem?_ofFn,dite_eq_left j.isLt]

theorem fits (limit : t < 2^64) : (select a ok fit g).Fits (capture a) := by
  have len : (capture a).counts.len = t := List.length_ofFn
  have rlen : (capture a).roots.len = t := List.length_ofFn
  have olen : (capture a).offsets.len = t+1 := by
    change (partials (List.ofFn a.rows)).length = _
    rw [partials_length,List.length_ofFn]
  refine ⟨fun s => ?_,fun s => ?_,fun s => ?_,fun s => ?_,fun s => ?_,fun s => ?_,
    fun s => ?_,fun s => ?_⟩
  · rw [len]
    exact (owner a ok ⟨g,s⟩).isLt
  · exact read Cell.word a.rows (owner a ok ⟨g,s⟩)
  · rw [rlen]
    exact (owner a ok ⟨g,s⟩).isLt
  · exact read root a.commit (owner a ok ⟨g,s⟩)
  · exact Nat.lt_of_le_of_lt (owner a ok ⟨g,s⟩).isLt limit
  · rw [olen]
    exact Nat.succ_lt_succ (owner a ok ⟨g,s⟩).isLt
  · exact ofList_get Cell.word _ (lower a.rows (owner a ok ⟨g,s⟩))
  · exact ofList_get Cell.word _ (upper a.rows (owner a ok ⟨g,s⟩))

end Index

end Resolution

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
