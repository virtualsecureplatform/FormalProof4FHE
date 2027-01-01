module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitArgMapRead

@[expose] public section
/-! Only a successful question-mark branch can provide the extracted request vector. -/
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

theorem quiet_saved (tr : Transition lib i j mem after) (clean : lib.cleanup = Parents.discard)
    (no : (source i j).any (fun b => quiet b.exit) = true)
    (ok : plainBlock keep i j = true) : Loop.Wiring.Kept keep mem after := by
  refine unchanged_import tr clean ?_ ok
  intro _ _ _ _ _ issued
  obtain ⟨_,_,_,_,⟨_,_,hit,_,op⟩,_⟩ := issued
  rw [hit,Option.any_some,op] at no
  contradiction

theorem request_extracted (tr : Transition lib 24 15 mem after)
    (bad : mem (.localSlot 9) = .data 750 (some 1) [payload]) : False := by
  obtain ⟨p,_,_,valid,pc,rfl,_⟩ := tr
  have exec : (source 24 15).bind (fun b => localSteps b.body p.mem) = some p.middle := by
    rw [←pc,valid.hit,Option.bind_some,valid.localRun]
  rw [←overwrite bad] at exec
  have no : (source 24 15).bind (fun b => localSteps b.body
      (replace p.mem (.localSlot 9) (.data 750 (some 1) [payload]))) = none := by rfl
  rw [no] at exec
  contradiction

theorem request_extract (tr : Transition lib 24 15 mem after)
    (ok : mem (.localSlot 9) = .data 750 (some 0) [.vector rows]) :
    after (.localSlot 8) = .vector rows := by
  apply tr.observed
  intro x fuel depth
  rw [←overwrite ok]
  rfl

theorem MapStorage.extracted (storage : MapStorage lib)
    (init : RegisteredRequests 11 origin)
    (trace : Walk lib 24 [7,11,13,15,18] origin mem) : RequestVector 8 mem := by
  obtain ⟨_,call,tail⟩ := trace.uncons
  obtain ⟨_,branch,tail⟩ := tail.uncons
  obtain ⟨_,inspect,tail⟩ := tail.uncons
  obtain ⟨_,take,tail⟩ := tail.uncons
  have carried := (quiet_saved inspect storage.clean (keep := [9])
    (by decide +kernel) (by decide +kernel)).slot_eq List.mem_cons_self
  have final := (quiet_saved tail.single storage.clean (keep := [8])
    (by decide +kernel) (by decide +kernel)).slot_eq List.mem_cons_self
  have result := transfer_step branch (src := 10) (dst := 9) (fromTag := 751) (toTag := 750)
    (by decide +kernel) (by decide +kernel)
  rcases result with ⟨_,inputOK,outputOK⟩ | ⟨_,bad⟩
  · obtain ⟨rows,rfl,shape⟩ := storage.result.result call init inputOK
    exact ⟨rows,final.trans (request_extract take (carried.trans outputOK)),shape⟩
  exact (request_extracted take (carried.trans bad)).elim

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
