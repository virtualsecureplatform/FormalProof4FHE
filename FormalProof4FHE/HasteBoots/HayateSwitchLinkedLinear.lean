module
public import FormalProof4FHE.HasteBoots.HayateSwitchCompareReturn
public import FormalProof4FHE.HasteBoots.HayateSwitchLinkedBatch
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameEngine

@[expose] public section
/-! Link the extracted linear helpers at their monomorphized call sites.
Dispatch equality is pointwise and includes unsuccessful calls and
the complete transcript cursor. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Linked
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model

def compareSlot (x y : Slot a) : Option (Slot a) :=
  match x,y with
  | .custom (.scalar u),.custom (.scalar v) =>
    match Compare.different u v with
    | some (.flag b) => some (.flag b)
    | _ => none
  | _,_ => none

theorem compare_eq (x y : Slot a) : compareSlot x y = compareValues x y := by
  unfold compareSlot compareValues
  split
  · rw [Compare.different_eq]
  · rename_i h
    split
    · exact False.elim (h _ _ rfl rfl)
    · rfl

def linearRead (api : Backend) (top : Fin 6) (id : ℕ) (xs : List (Slot a))
    (h : Cursor) : Read a :=
  match id,xs with
  | 26,[w] => (initialResidual top w).map (·,h)
  | 36,[v,z,ans,.custom (.rows d γ),.custom (.index j ids),obs] =>
    if d < 64 then (assemble j v z ans γ ids obs).map (·,h) else none
  | 40,[x,y] => (compareSlot x y).map (·,h)
  | 52,[.custom (.scalar v),poly,.custom (.scalar z)] =>
    (advance v (elements poly) z).map (·,h)
  | _,_ => Model.read api top id xs h

def linearWrite (c : Config a) (id : ℕ) (v : Slot a) (xs : List (Slot a))
    (h : Cursor) : Write a :=
  match id,v,xs with
  | 38,.custom .tape,[b] => batchDraw c h b
  | _,_,_ => Model.write c id v xs h

theorem linearRead_eq (api : Backend) (top : Fin 6) :
    linearRead (a := a) api top = Model.read api top := by
  funext id xs h
  unfold linearRead
  split
  · rw [initialResidual_eq]
    rfl
  · rename_i d γ j ids obs
    change (if d < 64 then _ else none) = (if d < 64 then _ else none)
    split
    · rw [assemble_eq _ _ _ _ _ _ _ (by assumption)]
      rfl
    · rfl
  · rw [compare_eq]
    rfl
  · rw [advance_eq,Option.map_map]
    rfl
  · rfl

theorem linearWrite_eq (c : Config a) : linearWrite c = Model.write c := by
  funext id v xs h
  unfold linearWrite
  split
  · rw [batchDraw_eq]
    rfl
  · rfl
end Linked

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
