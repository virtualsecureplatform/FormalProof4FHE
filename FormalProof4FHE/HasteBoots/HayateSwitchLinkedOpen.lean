module
public import FormalProof4FHE.HasteBoots.HayateSwitchOpenAuth
public import FormalProof4FHE.HasteBoots.HayateSwitchLinkedTape

@[expose] public section
/-! Use both extracted opening calls in the verifier's dispatch table.
Each success carries the same hash inputs and observed values into
the subsequent claim batch. -/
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


def openRead (api : Backend) (top : Fin 6) (id : ℕ) (xs : List (Slot a))
    (h : Cursor) : Read a :=
  match id,xs with
  | 34,[.custom (.opening op),layer,.custom (.digest r),.custom (.index j ids),.flag base] =>
    if stageKey layer = some j then authenticate api a j op r ids base h else none
  | 35,[.custom (.opening op),.custom (.index j ids),.custom (.rows _ γ),.flag base] =>
    (observed j op ids γ base).map (·,h)
  | _,_ => tapeRead api top id xs h

theorem openRead_eq (api : Backend) (top : Fin 6) :
    openRead (a := a) api top = Model.read api top := by
  funext id xs h
  unfold openRead
  rw [tapeRead_eq]
  split
  · rw [auth_eq]
    rfl
  · rw [observed_eq]
    rfl
  · rfl
end Linked

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
