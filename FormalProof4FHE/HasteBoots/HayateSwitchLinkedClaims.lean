module
public import FormalProof4FHE.HasteBoots.HayateSwitchLinkedChunk

@[expose] public section
/-! The release claim constructor. The library iterator records its
chunk width and closure, then collect evaluates the closure in order.
The final extension mutates the local vector through its borrow. -/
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

def claimCalls : Calls (Atom a) Unit := fun id xs m =>
  match id,xs with
  | 5,[.custom (.rows d _)] => some (.word (2^d),m)
  | 58,[v,.word width] => some (.pair v (.word width),m)
  | 105,[chunks,cap] => some (.pair chunks cap,m)
  | 106,[it] =>
    match (it.field 0).field 1 with
    | .word width =>
      (collectChunks (it.field 1) (elements ((it.field 0).field 0)) width).map
        fun vs => ((vector vs).cell,m)
    | _ => none
  | 107,[.ptr p,v] =>
    some (.empty,m.write p (vector (elements (m.slots p) ++ elements v)).cell)
  | _,_ => none

def claimVM : Machine (Atom a) Unit := ⟨Code.sexticGlobal,claimCalls⟩

def claimArgs (j : Fin 6) (v z ans : Slot a) (γ : Fin d → K)
    (ids : (P a j).Draws) (y : Slot a) : List (Slot a) :=
  [v,z,(vector (elements ans)).cell,.custom (.rows d γ),.custom (.index j ids),y]

def assemble (j : Fin 6) (v z ans : Slot a) (γ : Fin d → K)
    (ids : (P a j).Draws) (y : Slot a) : Option (Slot a) :=
  Code.evaluate claimVM Code.newClaims 6 (claimArgs j v z ans γ ids y)

theorem assemble_eq (j : Fin 6) (v z ans : Slot a) (γ : Fin d → K)
    (ids : (P a j).Draws) (y : Slot a) (size : d < 64) :
    assemble j v z ans γ ids y = some (Model.assemble a j v z ans γ ids y) := by
  let xs := claimArgs j v z ans γ ids y
  let m := Code.before claimVM Code.newClaims 3 xs ()
  let get := ((m.slots 8).field 1).field
  let vs := List.ofFn (collapse γ (replies ((elements ans).length / 2^d) d (elements ans)))
  have step : Code.invoke claimVM Code.newClaims 4 xs () =
      Code.resume 7 12 ((collectChunks (.data 0 get)
        (elements (vector (a := a) (elements ans)).cell) (2^d)).map
          fun zs => ((vector zs).cell,m)) := by rfl
  rw [elements_vector,collectChunks_eq γ _ _ (by rfl) size] at step
  have ret : Code.invoke claimVM Code.newClaims 6 xs () = .returned
      (.data 0 fun
        | 0 => v
        | 1 => z
        | 2 => .custom (.index j ids)
        | 3 => (vector (elements (vector (a := a) vs).cell ++ elements y)).cell
        | _ => .empty) () := by
    rw [Code.invoke_add _ _ 4 2,step]
    refine congrArg (fun f => Progress.returned (Cell.data 0 f) ()) ?_
    funext i
    match i with
    | 0 | 1 | 2 | 3 | _+4 => rfl
  rw [elements_vector] at ret
  unfold assemble Code.evaluate
  rw [Code.eval_iff.mpr ret]
  rfl
end Linked

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
