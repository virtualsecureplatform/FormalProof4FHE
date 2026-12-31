module
public import FormalProof4FHE.HasteBoots.HayateJointEngineResolveIndex

@[expose] public section
/-! Show that the concrete vector returned for each packed Rust entry has precisely the permutation index at every row. -/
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

theorem view_eq {X : Type} (put : X → Slot) (f : Fin t → X) :
    ofList put (List.ofFn f) = ⟨t,fun i => if h : i < t then put (f ⟨i,h⟩) else .empty⟩ := by
  simp only [ofList,List.length_ofFn]
  congr 1
  funext i
  rw [List.getElem?_ofFn]
  split <;> rfl

def startRow (s : Fin (count a (rep a g))) := WhirTableRows.offset a.rows (owner a ok ⟨g,s⟩)

def row (i : Fin (width a ok g)) := (Directory.permutation a ok ⟨g,i⟩).val

theorem row_list :
    (select a ok fit g).batch.flatten = List.ofFn (row a ok g) := by
  change (blocks (startRow a ok g) (height a ok g)).flatten = _
  refine List.ext_getElem (by rw [block_length,List.length_ofFn]; rfl) ?_
  intro i hi hj
  let j : Fin (width a ok g) := ⟨i,by simpa only [List.length_ofFn] using hj⟩
  have eq : (blocks (startRow a ok g) (height a ok g)).flatten[j.val]? = some (row a ok g j) := by
    obtain ⟨⟨s,k⟩,hk⟩ := (finSigmaFinEquiv (n := height a ok g)).surjective j
    rw [← hk,block_get]
    exact congrArg some (Directory.offset a ok g s k).symm
  rw [List.getElem_ofFn]
  exact (List.getElem?_eq_some_iff.mp eq).choose_spec

theorem rows_eq :
    (select a ok fit g).value = Context.group (layout a ok) g := by
  rw [Selection.value,row_list,integers,view_eq]
  rfl

def unpack (x : HayateRustGroups.Group) := tuple x.1 (integers x.2)

abbrev verify := ∀ s, (select a ok fit g).correct H (capture a) s

theorem one (limit : t < 2^64) :
    callGroup H (capture a).cell (unpack (entry a ok g)) =
      some (if verify H a ok fit g then Deferred.ok (Context.group (layout a ok) g) else wrong) := by
  have eq := (select a ok fit g).returned H (capture a) (fits a ok fit g limit)
  rw [rows_eq] at eq
  exact eq

theorem all : (∀ y, verify H a ok fit y) ↔ Directory.resolve a ok fit H := Iff.rfl

end Index

end Resolution

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
