module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitArgList

@[expose] public section
/-! Trace the request allocation and metadata through the stacked wrapper. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Sends Before)
open Loop.Wiring (Kept Outer)
open Loop.Wiring.Scratch (locals_kept prepared_kept)
variable {α S : Type} {i j k n d fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post after taken middle : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {lift : Bool}
    {keep : List Nat} {ptr : Addr} {raw : Datum} {cells : PortCells}
open HayateRustUllbcMirror (Mirror)
open HayateRustUllbcRelocate (map_eq)
variable {ys : List Datum} {req : Request}
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (observedSlot Transition)
open Parents (apart reborrow)

open HayateRustMir (events)
open HayateRustSimulation (events_append)
open HayateRustUllbcHeap (Root)
open Loop (outgoing outgoing_step)
open Erasure (State)
variable {T : Type} {l limit remaining : Nat} {D : Type} {mark : D} {pc : Option Nat}
    {ps₀ : List (Passage S)} {rule : Nat → Heap → Nat → Prop}
    {origin : Heap} {machine : Imports (State α T)} {point : Decode α (State α T)}
    {input : Input α (State α T)}
variable {start stop : State α T} {path : List (Passage (State α T))}
    {dst src : Nat}
variable {g : DigestLoop} {part part' : LoopPart}
variable {v₀ : LoopBound} {s₀ : Nat}
open Parents (mutableAt)
open Loop.Wiring.Scratch (plainStep resultMem)
open Loop.Wiring (Wired)
open Loop (quiet_frame producer)
open HayateRustUllbcEffects (Change effects)
open HayateRustUllbcStore (away replace root_eq)
variable {r : Nat} {cs : List Change} {w : Datum}

open Loop.Wiring.Prelude (Walk)
open Parents (readPart)
variable {ℓ tx size : Nat}
open HayateRustUllbcEffects (base)
variable {f : PureFn}
open Parents (Nested)
open HayateRustUllbc (BasicBlock Invocation)
open HayateRustVerifiers (role)
variable {inv : Invocation} {bb : BasicBlock} {it : DigestIter}
    {b : Bool} {v : Entry} {api : Surface} {a₀ a₁ : Addr}
variable {rows slots : List Datum} {cell cfg : Datum} {root : Root} {pcs : List Nat}
variable {a₂ : Addr} {mid : Heap} {out : Datum} {srcTag dstTag fn : Nat}
    {cols : List Datum} {payload : Datum} {sourceRows : List Datum}

theorem RegisteredRequests.cross (valid : RegisteredRequests src mem)
    (sent : Sends i j k mem after)
    (saved : keeps [] i j = true) (arg : carries i j n d = true)
    {lo u v h t : Nat}
    (safe : apart i j lo 1 src d = true)
    (copy : (source i j).map (fun b => (b.body.drop lo).take 1) =
      some [reborrow src d u v h t]) :
    RegisteredRequests (n+1) after := by
  obtain ⟨ℓ,size,ptr,stored⟩ := valid
  obtain ⟨_,taken,xs,ops,kept,rfl,args⟩ := sent.unpack saved
  exact ⟨2*ℓ+1,size,(args _ _ arg).trans (congrArg (value push) (ops.slice ptr safe copy)),
    stored.move ((mirror k taken xs _).trans (congrArg (value push) (kept.allocations ℓ)))⟩

structure StackStorage (lib : Imports S) : Prop where
  clean : lib.cleanup = Parents.discard
  protect : ∀ j ∈ rowPrior 22, ImportAt lib 22 j false [5]

theorem StackStorage.held (storage : StackStorage lib)
    (start₀ : RegisteredRequests 5 origin) (prior : Before lib 22 34 origin mem) :
    RegisteredRequests 5 mem := by
  have clear : (rowPrior 22).all (plainBlock [5] 22) = true := by decide +kernel
  refine row_last (lib := lib) (i := 22) (j := 34) (origin := origin)
    (F := RegisteredRequests 5) ?_
  apply row_history prior (dst := 34) (by simp [inInterval]) (by decide +kernel)
    (by decide) start₀
  intro j m t inside _ live step
  exact live.kept (unchanged_import step storage.clean (storage.protect _ inside)
    (List.all_eq_true.mp clear j inside))

theorem StackStorage.relay (storage : StackStorage lib)
    (start₀ : RegisteredRequests 5 origin) (call : Nested lib 22 34 24 origin after) :
    RegisteredRequests 4 after := by
  obtain ⟨mem,prior,sent⟩ := call
  exact (storage.held start₀ prior).cross sent (by decide +kernel)
    (n := 3) (d := 64) (lo := 3) (u := 40700) (v := 19642) (h := 533) (t := 40779)
    (by decide +kernel) (by decide +kernel) rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
