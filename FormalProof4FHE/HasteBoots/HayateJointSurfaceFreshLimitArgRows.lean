module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitArgPreflight

@[expose] public section
/-! Track both dimensions of the canonical request vector when parent storage is relocated. -/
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

def requestWidth : Datum → Option Nat
  | .data 310 none [_,.vector slots] => some slots.length
  | _ => none

def RequestShape (rows : List Datum) :=
  rows.length ≤ 32 ∧ ∀ x ∈ rows, ∃ n, requestWidth x = some n ∧ n ≤ 32

theorem RequestShape.move (shape : RequestShape rows) :
    RequestShape (rows.map (value push)) := by
  refine ⟨by simpa only [List.length_map] using shape.1,?_⟩
  intro _ hit
  obtain ⟨r,member,rfl⟩ := List.mem_map.mp hit
  obtain ⟨n,width,le⟩ := shape.2 _ member
  unfold requestWidth at width
  split at width <;> try contradiction
  cases width
  exact ⟨_,by simp only [value,map_eq,List.map_cons,List.map_nil,
    requestWidth,List.length_map],le⟩

def RequestCell (root : Root) (size : Nat) (m : Heap) :=
  ∃ rows, m root = .vector rows ∧ rows.length = size ∧ RequestShape rows

theorem RequestCell.move (stored : RequestCell root size mem)
    (copy : after (push root) = value push (mem root)) : RequestCell (push root) size after := by
  obtain ⟨rows,read,len,shape⟩ := stored
  rw [read,value,map_eq] at copy
  exact ⟨_,copy,(List.length_map ..).trans len,shape.move⟩

theorem RequestCell.preserved (stored : RequestCell root size mem)
    (same : after root = mem root) : RequestCell root size after := by
  obtain ⟨rows,read,len,shape⟩ := stored
  exact ⟨_,same.trans read,len,shape⟩

structure RequestTable (mem : Heap) (tx ℓ size : Nat) : Prop extends RequestView mem tx ℓ size where
  stored : RequestCell (.allocation ℓ) size mem

def RequestsReady (mem : Heap) := ∃ tx ℓ size, RequestTable mem tx ℓ size

theorem RequestsReady.initial (ok : RequestsReady mem) : RequestInitial mem := by
  obtain ⟨_,_,_,view⟩ := ok
  exact ⟨_,_,_,view.toRequestView⟩

theorem RequestTable.held (table : RequestTable mem tx ℓ size)
    (safe : RowKept [1,4] ℓ mem after) : RequestTable after tx ℓ size :=
  ⟨table.toRequestView.held safe,table.stored.preserved safe.cell⟩

theorem PreflightStorage.requests (storage : PreflightStorage lib)
    (init : RequestsReady origin) (call : Nested lib 76 27 86 origin after) :
    RequestsReady after := by
  obtain ⟨tx,ℓ,n,ready⟩ := init
  refine ⟨_,_,_,storage.transfer ready.toRequestView call,?_⟩
  obtain ⟨mem,prior,send⟩ := call
  have live := ready.held (storage.kept ready.toRequestView prior)
  obtain ⟨middle,taken,xs,_,kept,rfl,_⟩ := send.unpack (keep := []) (by decide +kernel)
  exact live.stored.move ((mirror 86 taken xs _).trans
    (congrArg (value push) (kept.allocations ℓ)))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
