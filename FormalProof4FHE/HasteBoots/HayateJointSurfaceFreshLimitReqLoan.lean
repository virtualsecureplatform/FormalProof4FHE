module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitReqStorage

@[expose] public section
/-! The only mutable loan from issue_requests reaches the separate transcript allocation. -/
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

set_option maxRecDepth 96000 in
theorem RequestMethods.loan (methods₀ : RequestMethods lib)
    (prior : Before lib 86 15 origin mem)
    (live : RequestView mem tx ℓ size) : RowLoans 86 15 ℓ issueSlots mem := by
  refine row_loan (d := 27) (tx := tx) (by decide +kernel) rfl ?_ live.distinct
  intro m ops
  rw [(ops.kept (keep := [27]) (by decide +kernel)).slot_eq List.mem_cons_self]
  exact methods₀.transcript prior live

def issueStable (src : Nat) :=
  issueActive src && shieldBlock issueSlots 86 src &&
    (src == 15 || (mutableAt 86 src).all List.isEmpty)

theorem RequestMethods.stable (methods₀ : RequestMethods lib)
    (tr : Transition lib 86 src mem after)
    (prior : Before lib 86 src origin mem)
    (live : RequestIndex mem tx ℓ size j)
    (ok : issueStable src = true) : RequestIndex after tx ℓ size j := by
  simp only [issueStable,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨active,stable⟩,loans⟩ := ok
  refine live.held (row_transition tr (by decide) live.base
    (ImportAt.row (methods₀.localSlots _ active)) methods₀.clean ?_ stable)
  rcases loans with rfl | empty
  · exact methods₀.loan prior live.toRequestView
  exact no_row_loans empty

def issueHead (tx ℓ size : Nat) (mem : Heap) (r : Nat) :=
  ∃ j, RequestIndex mem tx ℓ size j ∧ j ≤ size ∧ j+r = 32

def issueTest (tx ℓ size : Nat) (mem : Heap) (r : Nat) :=
  ∃ j, RequestIndex mem tx ℓ size j ∧ j ≤ size ∧ j+r = 32 ∧
    mem (.localSlot 9) = .bits j ∧ mem (.localSlot 10) = .bits size

def issueBody (tx ℓ size : Nat) (mem : Heap) (r : Nat) :=
  ∃ j, RequestIndex mem tx ℓ size j ∧ j < size ∧ j+1+r = 32

def issueBound (tx ℓ size : Nat) : LoopBound :=
  ⟨issueHead tx ℓ size,issueTest tx ℓ size,issueBody tx ℓ size⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
