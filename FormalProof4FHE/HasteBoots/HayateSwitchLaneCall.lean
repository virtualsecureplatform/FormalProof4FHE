module
public import FormalProof4FHE.HasteBoots.HayateSwitchLaneIndex
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePath

@[expose] public section
/-! The outer terminal closure first collects base coordinates,
encodes the full table and indexes the claim vector from the number of
point claims. The final iterator short-circuits in increasing order. -/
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

namespace Lanes
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model
variable {p : Plan K}


abbrev Encode (p : Plan K) := Encoder p → List Goldilocks → Option (Word p)

def codeword (enc : Encoder p) (m : Fin p.k → Goldilocks) : Word p :=
  fun i => projected enc.g enc.a i m

def law (e : Encode p) (enc : Encoder p) :=
  ∀ m : Fin p.k → Goldilocks, e enc (List.ofFn m) = some (codeword enc m)

def indexFrom (xs : List K) (range : V p) : Option (V p) := do
  let .word i := range.field 0 | none
  if i ≤ xs.length then some (.custom (.value (xs.drop i))) else none

def calls (e : Encode p) : Calls (Data p) Unit := fun id xs m =>
  match id,xs with
  | 20,[x] | 142,[x] | 167,[x] | 101,[x] | 33,[x] | 169,[x] => some (x,m)
  | 166,[.custom (.value table),cap] => do
    let .word d := cap.field 0 | none
    let ys ← table.mapM (project p d)
    return (.custom (.coords ys),m)
  | 168,[.custom (.plan enc),.custom (.coords ys)] => (e enc ys).map fun f =>
    (.custom (.code f),m)
  | 170,[.vector n _] => some (.word n,m)
  | 135,[.custom (.value ys),range] => (indexFrom ys range).map (·,m)
  | 171,[.custom (.indices ids),.custom (.value vs)] => some (.custom (.pairs (ids.zip vs)),m)
  | 172,[.ptr k,cap] => do
    let .custom (.pairs pairs) := m.slots k | none
    let .custom (.code f) := cap.field 0 | none
    let .word d := cap.field 1 | none
    let pass ← pairs.allM (equal f d)
    return (.flag pass,m)
  | _,_ => none

def vm (e : Encode p) : Machine (Data p) Unit := ⟨Code.sexticGlobal,calls e⟩

structure Input (p : Plan K) where
  enc : Encoder p
  table : p.Message
  ids : p.Draws
  values : List K
  offset : ℕ

def Input.indices (q : Input p) := (picks q.ids).sort (· ≤ ·)

def Input.capture (q : Input p) : V p :=
  .data 0 fun
    | 0 => .custom (.value (List.ofFn q.table))
    | 1 => .pair (.custom (.plan q.enc)) .empty
    | 2 => .vector q.offset (fun _ => .empty)
    | 3 => .custom (.indices q.indices)
    | 4 => .custom (.value q.values)
    | _ => .empty

def Input.args (q : Input p) (d : ℕ) : List (V p) := [q.capture,.pair (.word d) .empty]

def Input.coords (q : Input p) (d : Fin 6) (i : Fin p.k) := coordinate (q.table i) d

def Input.test (q : Input p) (e : Encode p) (d : ℕ) : Option Bool := do
  let .flag b ← Code.evaluate (vm e) Code.checkLane 15 (q.args d) | none
  return b

def Input.frame (q : Input p) (d : Fin 6) (pc : ℕ) (extra : Live (Data p) := []) :
    Code.Entry (Data p) Unit :=
  ⟨pc,extra ++ [(1,q.capture),(3,.word d.val)],()⟩

abbrev Path (e : Encode p) := Code.Path (vm e) Code.checkLane

end Lanes

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
