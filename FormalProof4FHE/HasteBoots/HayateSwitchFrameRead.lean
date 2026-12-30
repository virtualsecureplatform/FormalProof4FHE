module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameHeader
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameObserve

@[expose] public section
/-! Pure calls and their possible hash-log effects. The initial
stage is a public parameter. Only the tape constructor and opening
authentication can change the cursor in this dispatcher. -/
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

namespace Model
variable {a : Setup} {j k : Fin 6} {d n : ℕ}


abbrev Read (a : Setup) := Option (Slot a × Cursor)
abbrev Write (a : Setup) := Option (Slot a × Slot a × Cursor)

def read (api : Backend) (top : Fin 6) (id : ℕ) (xs : List (Slot a)) (h : Cursor) : Read a :=
  match id,xs with
  | 16,[params,root,w,v] => start api params root w v h
  | 24,[x] => some (.custom (rowFrom (elements x)),h)
  | 25,[u,v] => (dotExt u v).map (·,h)
  | 26,[w] => some (initResidual top w,h)
  | 29,[.custom (.digest r)] => some (digest r,h)
  | 34,[.custom (.opening op),layer,.custom (.digest r),.custom (.index j ids),.flag base] =>
    if stageKey layer = some j then some (auth api a j op r ids base h) else none
  | 35,[.custom (.opening op),.custom (.index j ids),.custom (.rows _ γ),.flag base] =>
    some (observed a j op ids γ base,h)
  | 36,[v,z,ans,.custom (.rows _ γ),.custom (.index j ids),obs] =>
    some (assemble a j v z ans γ ids obs,h)
  | 37,[r] => (finishResidual r).map (·,h)
  | 40,[x,y] => (compareValues x y).map (·,h)
  | 52,[.custom (.scalar v),poly,.custom (.scalar z)] =>
    (advance v (elements poly) z).map fun e => (scalar e,h)
  | _,_ => none

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
