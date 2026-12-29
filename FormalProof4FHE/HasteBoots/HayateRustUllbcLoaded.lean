module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGateState

@[expose] public section
/-!
# Separate the loaded argument values from service evaluation
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLoaded

open HayateRustUllbc HayateRustUllbcHeap
open HayateRustUllbcCall (Service)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcConditions (source)
open HayateRustUllbcFrame (Image enter)
open HayateRustCalls (Call)
open HayateRustAccepted (Surface)
open HayateRustPrepared (demo prepared)
open HayateRustSource (sourceBody)
open HayateRustUllbcPublic
open HayateRustUllbcCall (Reply Request)
open HayateRustUllbcExecute (invoke)
open HayateRustUllbcExecute (run)
open HayateRustUllbcDispatch
open HayateRustUllbcResume (fixed query advance resume)
open HayateRustUllbcFrame (layout)
open HayateRustUllbcReborrow
open HayateRustUllbcReborrow (complete)
open HayateRustUllbcForward
open HayateRustUllbcGate (selected branch)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {s : Surface} {a : Call α} {i fuel : Nat}
variable {x : Input} {mem : Heap} {v : Datum}
variable {next : Check} {reply : Answer} {wrapper : Bool}
variable {b : Bool}
def loaded (mem : Heap) (e : End) :
    Option (HayateRustUllbcCall.Function × List Datum × Heap) := do
  let .call inv .. := e | none
  let (req,after) ← HayateRustUllbcCall.prepare mem inv
  return (req.func,req.values,after)

theorem invoked {e : End} {decl : Nat} {args : List Datum} {after : Heap}
    (got : loaded mem e = some (.direct decl,args,after))
    (other : decl ≠ 34) (noError : decl ≠ 24) :
    HayateRustUllbcResume.reply (service next) mem e = deliver next decl after args := by
  cases e with
  | call inv d u =>
    simp only [loaded] at got
    obtain ⟨⟨req,h⟩,prepared,eq⟩ := Option.bind_eq_some_iff.mp got
    change some (req.func,req.values,h) = some (.direct decl,args,after) at eq
    obtain ⟨fn,tail⟩ := Prod.mk.inj (Option.some.inj eq)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj tail
    simp only [HayateRustUllbcResume.reply,prepared,Option.bind_eq_bind,Option.bind_some,
      service,fn,dispatch,deliver]
  | _ => contradiction
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLoaded
