module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitArgForward

@[expose] public section
/-! The preflight path keeps the transcript loan separate from the request allocation. -/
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

def preflightPath : List Nat := [0,2,4,7,11,13,15,17,19,21,23,27]

structure PreflightStorage (lib : Imports S) : Prop where
  clean : lib.cleanup = Parents.discard
  safe : ∀ j ∈ preflightPath, RowImport lib 76 j 4 [1,4]

theorem preflight_path :
    Parents.backwards 76 preflightPath.contains = true ∧
    preflightPath.all (fun j => shieldBlock [1,4] 76 j &&
      (j == 27 || (mutableAt 76 j).all List.isEmpty)) = true := by decide +kernel

set_option maxRecDepth 96000 in
theorem preflight_loan (view : RequestView mem tx ℓ size) :
    RowLoans 76 27 ℓ [1,4] mem := by
  refine row_loan (d := 34) (tx := tx) (by decide +kernel) rfl ?_ view.distinct
  intro m ops
  exact ops.extract (lo := 7) (len := 1) view.transcript (by decide +kernel)
    (fun _ pointer => by rw [←overwrite pointer]; rfl)

theorem RequestView.held (view : RequestView mem tx ℓ size)
    (safe : RowKept [1,4] ℓ mem after) : RequestView after tx ℓ size :=
  ⟨(safe.slot_eq (by decide)).trans view.transcript,
    (safe.slot_eq (by decide)).trans view.requests,view.distinct,view.small⟩

theorem PreflightStorage.kept (storage : PreflightStorage lib)
    (init : RequestView origin tx ℓ size) (prior : Before lib 76 27 origin mem) :
    RowKept [1,4] ℓ origin mem := by
  refine prior.induct (F := RowKept [1,4] ℓ origin)
    preflight_path.1 (by decide) (by decide) (RowKept.refl _ _ _) ?_
  intro pc m t inside _ live tr
  have member := List.contains_iff_mem.mp inside
  have check := List.all_eq_true.mp preflight_path.2 _ member
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at check
  have present := init.held live
  refine live.trans (row_transition tr (by decide) present.base (storage.safe _ member)
    storage.clean ?_ check.1)
  rcases check.2 with rfl | empty
  · exact preflight_loan present
  exact no_row_loans empty

theorem PreflightStorage.transfer (storage : PreflightStorage lib)
    (init : RequestView origin tx ℓ size) (call : Nested lib 76 27 86 origin after) :
    RequestView after (2*tx+1) (2*ℓ+1) size := by
  obtain ⟨mem,prior,send⟩ := call
  have live := init.held (storage.kept init prior)
  obtain ⟨middle,_,_,ops,_,_,args⟩ := send.unpack (keep := []) (by decide +kernel)
  have next : middle (.localSlot 34) = txCell tx :=
    ops.extract (lo := 7) (len := 1) live.transcript (by decide +kernel)
      (fun _ pointer => by rw [←overwrite pointer]; rfl)
  have slice := ops.slice (lo := 13) (dst := 37) (a := 29056) (b := 19642) (c := 533)
    (e := 57157) live.requests (by decide +kernel) rfl
  have ne := live.distinct
  exact ⟨(args 0 34 (by decide +kernel)).trans (congrArg (value push) next),
    (args 3 37 (by decide +kernel)).trans (congrArg (value push) slice),
    by omega,live.small⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
