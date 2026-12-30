module
public import FormalProof4FHE.HasteBoots.HayateSwitchTapeWords
public import FormalProof4FHE.HasteBoots.HayateSwitchLinkedLinear

@[expose] public section
/-! Dispatch the extracted transcript helpers at the verifier boundary.
The tag, root, actual prepared weight branch and targets all come
from the live call arguments. -/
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


def openTape (api : Backend) (params root w v : Slot a) (h : Cursor) :
    Option (Slot a × Cursor) := do
  let .custom (.digest tag) := params.field 1 | none
  let .custom (.digest r) := root | none
  let d ← match w.field 1 with
    | .data 0 _ => some none
    | .data 1 get =>
      match get 0 with
      | .custom (.digest d) => some (some d)
      | _ => none
    | _ => none
  let s ← Transcript.start api.hash h tag r (elements (w.field 0)) d (elements v)
  return (tape,s)

theorem openTape_eq (api : Backend) (params root w v : Slot a) (h : Cursor) :
    openTape api params root w v h = Model.start api params root w v h := by
  unfold openTape Model.start
  cases params.field 1 <;> try rfl
  rename_i x
  cases x <;> try rfl
  cases root <;> try rfl
  rename_i y
  cases y <;> try rfl
  cases w.field 1 <;> try rfl
  rename_i n get
  match n with
  | 0 =>
    simp only [Option.bind_eq_bind,Option.bind_some,Transcript.start_eq,Option.pure_def]
    rfl
  | 1 =>
    generalize hd : get 0 = item
    have eta : get = fun | 0 => item | i+1 => get (i+1) := by
      funext i
      cases i
      · exact hd
      · rfl
    rw [eta]
    cases item <;> try rfl
    rename_i z
    cases z <;> try rfl
    simp only [Option.bind_eq_bind,Option.bind_some,Transcript.start_eq,Option.pure_def]
    rfl
  | _+2 => rfl

def tapeRead (api : Backend) (top : Fin 6) (id : ℕ) (xs : List (Slot a))
    (h : Cursor) : Read a :=
  match id,xs with
  | 16,[params,root,w,v] => openTape api params root w v h
  | _,_ => linearRead api top id xs h

def tapeWrite (c : Config a) (id : ℕ) (v : Slot a) (xs : List (Slot a))
    (h : Cursor) : Write a :=
  match id,v,xs with
  | 21,.custom .tape,[.word tag,x] =>
    (Transcript.fields c.api.hash h tag (elements x)).map (.empty,tape,·)
  | 30,.custom .tape,[.word tag,.custom (.digest r)] =>
    (Transcript.bind c.api.hash h tag (List.ofFn r)).map (.empty,tape,·)
  | _,_,_ => linearWrite c id v xs h

theorem tapeRead_eq (api : Backend) (top : Fin 6) :
    tapeRead (a := a) api top = Model.read api top := by
  funext id xs h
  unfold tapeRead
  rw [linearRead_eq]
  split
  · rw [openTape_eq]
    rfl
  · rfl

theorem tapeWrite_eq (c : Config a) : tapeWrite c = Model.write c := by
  funext id v xs h
  unfold tapeWrite
  rw [linearWrite_eq]
  split
  · rw [Transcript.fields_eq]
    rfl
  · rw [Transcript.bind_eq]
    rfl
  · rfl

end Linked

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
