module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitVirtualView

@[expose] public section
/-! Recover the registered request slice at every entry to the stacked verifier. -/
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

def virtualBack (b : Bool) : Incoming
  | j => if j = stackPC b 122 then some (stackPC b 116)
    else if j = stackPC b 116 then some (stackPC b 110)
    else if j = stackPC b 110 then some (stackPC b 106)
    else if j = stackPC b 106 then some (stackPC b 102)
    else if j = stackPC b 102 then some (stackPC b 98)
    else if j = stackPC b 98 then some (stackPC b 91)
    else none

set_option maxHeartbeats 16000000 in
theorem virtual_back (b : Bool) : uniqueFrom (stackFrame b) (virtualBack b) = true := by
  cases b <;> decide +kernel

theorem VirtualMethods.view (methods : VirtualMethods lib)
    (prior : Before lib (stackFrame b) (stackPC b 122) origin mem) :
    StackView b 181 mem := by
  obtain ⟨_,_,walk⟩ := prior.segment (srcPC := stackPC b 91)
    (pcs := buildPCs b ++ [stackPC b 110,stackPC b 116]) (virtual_back b)
    (by cases b <;> decide) (by cases b <;> decide)
  obtain ⟨_,first,tail⟩ := walk.split
  obtain ⟨_,borrowed,sliced⟩ := tail.uncons
  exact methods.reborrow sliced.single (methods.borrow borrowed (methods.built first))

theorem VirtualMethods.sent (methods : VirtualMethods lib)
    (called : Nested lib (stackFrame b) (stackPC b 122) 22 origin after) :
    RegisteredRequests 5 after := by
  obtain ⟨mem,prior,sent⟩ := called
  obtain ⟨n,stored,ptr⟩ := methods.view prior
  obtain ⟨mid,taken,xs,ops,kept,rfl,args⟩ :=
    sent.unpack (keep := [stackReg b 161]) (by cases b <;> decide +kernel)
  have arg := ((ops.kept (keep := [stackReg b 181])
    (by cases b <;> decide +kernel)).slot_eq List.mem_cons_self).trans ptr
  refine ⟨2 * stackReg b 161,n,
    (args 4 (stackReg b 181) (by cases b <;> decide +kernel)).trans
      (congrArg (value push) arg),?_⟩
  exact stored.move ((mirror 22 taken xs _).trans
    (congrArg (value push) (kept.slot_eq List.mem_cons_self)))

theorem AtEntry.stack (entered : AtEntry lib pick entry 22 after) :
    ∃ b m, AtEntry lib pick entry (stackFrame b) m ∧
      Nested lib (stackFrame b) (stackPC b 122) 22 m after := by
  obtain ⟨i,j,m,seen,allowed,call⟩ := entered.caller (by decide)
  simp only [countCaller,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at allowed
  rcases allowed with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨true,m,seen,call⟩
  · exact ⟨false,m,seen,call⟩

theorem AtEntry.registered (methods : VirtualMethods lib)
    (entered : AtEntry lib pick entry 22 after) : RegisteredRequests 5 after := by
  obtain ⟨_,_,_,call⟩ := entered.stack
  exact methods.sent call


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
