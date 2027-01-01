module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitVirtualRecord

@[expose] public section
/-! Exclude the failure variant at both request extraction blocks. -/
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
variable {site : Bool} {response : Datum} {names : List Nat}
    {width : Nat} {spec : Fin n → HayateLookupRequests.Spec width}

set_option maxRecDepth 96000 in
theorem virtual_extracted (tr : Transition lib (stackFrame b) (stackPC b 106) mem after)
    (bad : mem (.localSlot (stackReg b 164)) = .data 314 (some 1) [payload]) : False := by
  obtain ⟨p,_,_,valid,pc,rfl,_⟩ := tr
  have exec : (source (stackFrame b) (stackPC b 106)).bind
      (fun raw => localSteps raw.body p.mem) = some p.middle := by
    rw [←pc,valid.hit,Option.bind_some,valid.localRun]
  rw [←overwrite bad] at exec
  have no : (source (stackFrame b) (stackPC b 106)).bind (fun raw => localSteps raw.body
      (replace p.mem (.localSlot (stackReg b 164)) (.data 314 (some 1) [payload]))) = none := by
    cases b <;> rfl
  rw [no] at exec
  contradiction

set_option maxRecDepth 96000 in
theorem virtual_extract (tr : Transition lib (stackFrame b) (stackPC b 106) mem after)
    (ok : mem (.localSlot (stackReg b 164)) =
      .data 314 (some 0) [.tuple [.vector rows,.vector cols]]) :
    after (.localSlot (stackReg b 161)) = .vector rows := by
  apply tr.observed
  intro x fuel depth
  rw [←overwrite ok]
  cases b <;> rfl

def buildPCs (b : Bool) := [91,98,102,106].map (stackPC b)

theorem VirtualMethods.built (methods : VirtualMethods lib)
    (trace : Walk lib (stackFrame b) (buildPCs b) origin mem) :
    RequestVector (stackReg b 161) mem := by
  obtain ⟨_,call,tail⟩ := trace.uncons
  obtain ⟨_,branch,tail⟩ := tail.uncons
  obtain ⟨_,inspect,tail⟩ := tail.uncons
  have carried := (quiet_saved inspect methods.clean (keep := [stackReg b 164])
    (by cases b <;> decide +kernel) (by cases b <;> decide +kernel)).slot_eq List.mem_cons_self
  have result := transfer_step branch (src := stackReg b 165) (dst := stackReg b 164)
    (fromTag := 315) (toTag := 314)
    (by cases b <;> decide +kernel) (by cases b <;> decide +kernel)
  rcases result with ⟨_,inputOK,outputOK⟩ | ⟨_,bad⟩
  · obtain ⟨rows,_,rfl,shape⟩ := methods.result call inputOK
    exact ⟨rows,virtual_extract tail.single (carried.trans outputOK),shape⟩
  exact (virtual_extracted tail.single (carried.trans bad)).elim


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
