module
public import FormalProof4FHE.HasteBoots.HayateSwitchOpenColumn

@[expose] public section
/-! The release symbol-length guard, complete-column slices and
order of iteration. An absent result is different from a stopped
execution of the helper. -/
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

namespace Columns
open InputIndexedOracle (Byte Input)
open WhirMultiProof (Raw raw array)
open TranscriptFrame (littleEndian sized)
open NativeTranscript (utf8)
open WhirMultiProof (baseValue)
variable {n d width : ℕ}


def widthOf (ws : List K) (base : Bool) :=
  (ws.length * (if base then 1 else 6)) % 2^64

def valueCall (id : ℕ) (xs : List V) : Option V :=
  match id,xs with
  | 5,[.custom (.fields ws)] => some (.word ws.length)
  | 99,[.custom (.raw ys)] => some (.word ys.length)
  | 100,[.custom (.indices is)] => some (.word is.length)
  | 101,[x] => some x
  | 102,[.custom (.raw ys),.word w] => some (.custom (.chunks (pieces w ys)))
  | 103,[.custom (.chunks cs),cap] => do
    let .flag base := cap.field 0 | none
    let .custom (.fields ws) := cap.field 1 | none
    let vs ← cs.mapM (one base ws)
    pure (.custom (.fields vs))
  | 104,[x] => some x
  | _,_ => none

def valueArgs (xs : List Raw) (ids : List ℕ) (ws : List K) (base : Bool) : List V :=
  [.pair (.custom (.raw xs)) .empty,.custom (.indices ids),.custom (.fields ws),.flag base]

def unpackResult : V → Option (Option (List K))
  | .data 0 _ => some none
  | .data 1 get =>
    match get 0 with
    | .custom (.fields vs) => some (some vs)
    | _ => none
  | _ => none

def values (xs : List Raw) (ids : List ℕ) (ws : List K) (base : Bool) :=
  (Code.evaluate (Code.plain valueCall) Code.values 11 (valueArgs xs ids ws base)).bind unpackResult

theorem values_eq (xs : List Raw) (ids : List ℕ) (ws : List K) (base : Bool) :
    values xs ids ws base =
      if xs.length = (widthOf ws base * ids.length) % 2^64 then
        ((pieces (widthOf ws base) xs).mapM (one base ws)).map some
      else some none := by
  let vm := Code.plain valueCall
  let args := valueArgs xs ids ws base
  let m := Code.before vm Code.values 5 args ()
  let len := (widthOf ws base * ids.length) % 2^64
  have step : Code.invoke vm Code.values 6 args () =
      .atBlock (if decide (xs.length ≠ len) then 10 else 11) m := by
    cases base <;> rfl
  by_cases size : xs.length = len
  · rw [ite_eq_left size]
    rw [ite_eq_right (by simp [size])] at step
    let z := Code.before vm Code.values 8 args ()
    let cols := (pieces (widthOf ws base) xs).mapM (one base ws)
    have through : Code.invoke vm Code.values 9 args () =
        Code.resume 18 17 ((cols.bind fun vs => some (Cell.custom (Item.fields vs))).map
          (·,z)) := by
      rw [Code.invoke_add _ _ 6 3,step]
      unfold z Code.before
      rw [Code.invoke_add _ _ 6 2,step]
      cases base <;> rfl
    unfold values Code.evaluate Code.eval
    rw [Code.invoke_add _ _ 9 2]
    erw [through]
    unfold cols
    cases (pieces (widthOf ws base) xs).mapM (one base ws) <;> rfl
  · rw [ite_eq_right size]
    rw [ite_eq_left (by simp [size])] at step
    unfold values Code.evaluate Code.eval
    rw [Code.invoke_add _ _ 6 5]
    erw [step]
    rfl

end Columns

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
