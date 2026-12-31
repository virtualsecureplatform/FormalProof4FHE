module
public import FormalProof4FHE.HasteBoots.HayateJointEngineHashReturn
public import FormalProof4FHE.HasteBoots.HayateJointResolverBodies
public import FormalProof4FHE.HasteBoots.HayateRustGroups

@[expose] public section
/-! Evaluate the width closure in the environment captured by Directory::resolve. Both outcomes of the bounds check are explicit. -/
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

def integers (xs : List ℕ) := ofList (Cell.word (X := Item)) xs

theorem integers_eq (xs : List ℕ) : Deferred.Init.indexes (integers xs).cell = xs := by
  rw [Deferred.Init.indexes,integers,Source.collect_ofList]
  exact List.map_id _

def widthCode : Code Item Unit :=
  ⟨Library.tableWidth,⟨empty,fun _ _ _ => none⟩⟩

def widthEntry (ns x : Slot) : Site Item Unit :=
  ⟨0,[(1,Deferred.ok ns),(2,Deferred.ok x)],()⟩

def getWidth (ns x : Slot) : Slot :=
  match widthCode.run (widthEntry ns x) empty 2 with
  | .returned y _ => y
  | _ => .empty

theorem check (ns : ArrayView) (j : ℕ) :
    widthCode.run (widthEntry ns.cell (.word j)) empty 1 =
      if decide (j < ns.len) = true then
        .atBlock 2 (widthCode.before (widthEntry ns.cell (.word j)) empty 0 0)
      else .stopped := rfl

theorem at_width (ns : ArrayView) (j : ℕ) (lt : j < ns.len) :
    getWidth ns.cell (.word j) = ns.get j := by
  have go := check ns j
  rw [ite_eq_left (decide_eq_true lt)] at go
  unfold getWidth Code.run
  unfold Code.run at go
  rw [Machine.run,go]
  change (if j < ns.len then ns.get j else .empty) = _
  rw [ite_eq_left lt]

theorem invalid_width (ns : ArrayView) (j : ℕ) (le : ns.len ≤ j) :
    widthCode.run (widthEntry ns.cell (.word j)) empty 2 = .stopped := by
  have go := check ns j
  rw [ite_eq_right (by simp [Nat.not_lt.mpr le])] at go
  unfold Code.run at go ⊢
  rw [Machine.run,go]
  rfl

def selected (ns tabs : Slot) := Deferred.Init.array (getWidth ns) tabs

theorem selected_eq (ns : ArrayView) (tables : Fin i → ℕ) (ws : Fin i → Raw)
    (lt : ∀ j, tables j < ns.len) (read : ∀ j, ns.get (tables j) = .word (ws j).val) :
    selected ns.cell (integers (List.ofFn tables)).cell = DirectoryHash.widths (List.ofFn ws) := by
  rw [selected,integers,Deferred.Init.array_ofList]
  have equal : (fun j => getWidth ns.cell (.word (tables j))) =
      fun j => Cell.word (X := Item) (ws j).val := by
    funext j
    rw [at_width _ _ (lt j),read]
  have eq := congrArg List.ofFn equal
  have same : (List.ofFn tables).map (getWidth ns.cell ∘ Cell.word) =
      (List.ofFn ws).map (Cell.word ∘ Fin.val) := by
    rw [List.map_ofFn,List.map_ofFn]
    exact eq
  have out := congrArg (ofList id) same
  rw [ofList_map,ofList_map] at out
  exact out

end Resolution

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
