module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceQuerySteps

@[expose] public section
/-! Execute every release block as a byte program. Private calls recurse through the same dispatcher, with unchanged moves, destination writes, result handling and cleanup. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1024
open Filter HayateRustUllbc
open HayateRustUllbcHeap (Heap Datum)
open HayateRustUllbcCall (Request Reply prepare)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcStore (write)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcResult (Payload)
open InputIndexedOracle (World)
open ByteOracle.Xof (table)
open ByteOracle.Xof.Deferred.Packed.Adaptive (Program thenSome)
open HayateWide (Reads)

namespace MachineCode
namespace Queries
variable {L i j visits fuel depth d n : ℕ} {S X Y : Type} {w : World}
    {x y z : S} {v : X} {b : Y} {lib : Imports S}
    {mem current after post : Heap} {req : Request} {ans : Reply} {pc : Option Nat}
    {raw : BasicBlock} {inv : Invocation} {exit : End} {xs : List Datum}
    {charge : S → ℕ}
variable {api : Library L S} {h : Handler S} {callers : ℕ → ℕ → Service L S}

def applyReply (inv : Invocation) (req : Request) (mem : Heap) (ans : Reply) (y : S) :
    Option (Heap × S) := do
  let v ← ans.value.present
  let updated ← effects mem req.values ans.changes
  let out ← write updated inv.dest v
  return (out,y)

def operation (service : Service L S) (i j : ℕ) (x : S) (mem : Heap) :
    End → Plan L S Heap
  | .call inv .. =>
    match prepare mem inv with
    | none => pureStep none
    | some (req,current) =>
      sequence (service i j x current req) fun ans y => pureStep (applyReply inv req current ans y)
  | _ => pureStep (some (mem,x))

def step (service : Service L S) (cleanup : Dispose) (i : ℕ)
    (raw : BasicBlock) (mem : Heap) (x : S) : Plan L S (Option Nat × Heap) :=
  match localSteps raw.body mem with
  | none => pureStep none
  | some middle =>
    sequence (operation service i raw.number x middle raw.exit) fun curr y =>
      pureStep ((leave cleanup false curr raw.exit).map fun r => (r,y))

def loop (service : Service L S) (cleanup : Dispose) (i : ℕ) :
    Nat → Option Nat → Heap → S → Plan L S Heap
  | _, none, mem, x => pureStep (some (mem,x))
  | 0, some _, _, _ => pureStep none
  | visits+1, some j, mem, x =>
    match source i j with
    | none => pureStep none
    | some raw =>
      sequence (step service cleanup i raw mem x) fun r y => loop service cleanup i visits r.1 r.2 y

def route (api : Library L S) (child : ChildService L S) : Service L S := fun i j x mem req =>
  match implementation i j req.func with
  | some k => child k x mem req.values
  | none =>
    match Results.lookup req.invocation.func with
    | some (id,op) =>
      pureStep ((Results.evaluate api.payload id op mem req.values).map fun v => (⟨v,[]⟩,x))
    | none => api.foreign i j x mem req

def stack (api : Library L S) (fuel : ℕ) : Nat → ChildService L S
  | 0 => fun _ _ _ _ => pureStep none
  | depth+1 => fun i x mem xs =>
    if i < count ∧ xs.length = (sourceBody i).arity then
      sequence (loop (route api (stack api fuel depth)) api.cleanup i fuel
        (some 0) (enter i mem xs) x) fun post y =>
          pureStep ((reply i mem xs post).map fun ans => (ans,y))
    else pureStep none

/-- The approximation uses one growing index for the response length
and both execution limits. No uniform fuel estimate is required. -/
def search (api : Library L S) : ChildService L S := fun i x mem xs d =>
  stack api d d i x mem xs d

theorem placed {updated : Heap} (ok : InvocationAt h i j x mem inv req current
    ans updated after y) :
    applyReply inv req current ans y = some (after,y) := by
  simp only [applyReply,ok.present,Option.bind_eq_bind,Option.bind_some,ok.changed,
    ok.placed,pure]

end Queries

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
