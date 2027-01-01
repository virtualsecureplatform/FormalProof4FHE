module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitArgResult

@[expose] public section
/-! Recover the canonical request list from the exact slice passed to verify_inner_algebra. -/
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

def requestBack : Incoming
  | 2 => some 0
  | 4 => some 2
  | 6 => some 4
  | 7 => some 6
  | 11 => some 7
  | 13 => some 11
  | 15 => some 13
  | 18 => some 15
  | 22 => some 18
  | _ => none

theorem stable_walk (trace : Walk lib i pcs origin mem)
    (clean : lib.cleanup = Parents.discard)
    (safe : ∀ j ∈ pcs, ImportAt lib i j false keep)
    (all : pcs.all (plainBlock keep i) = true) :
    Loop.Wiring.Kept keep origin mem := by
  induction trace with
  | nil => exact Loop.Wiring.Scratch.unchanged ..
  | cons first _ ih =>
    obtain ⟨ok,more⟩ := Bool.and_eq_true_iff.mp all
    exact (unchanged_import first clean (safe _ List.mem_cons_self) ok).trans
      (ih (fun _ h => safe _ (List.mem_cons_of_mem _ h)) more)

theorem MapStorage.early (storage : MapStorage lib)
    (trace : Walk lib 24 requestPrelude origin mem)
    (init : RegisteredRequests 11 origin) : RegisteredRequests 11 mem :=
  init.kept (stable_walk trace storage.clean
    (fun j h => storage.setup j (List.mem_cons_of_mem _ h)) (by decide +kernel))

theorem MapStorage.vector (storage : MapStorage lib) (input₀ : RegisteredRequests 4 origin)
    (prior : Before lib 24 22 origin mem) : RequestVector 8 mem := by
  have trace := prior.walk (pcs := 0 :: (requestPrelude ++ [7,11,13,15,18]))
    (back := requestBack) (by decide +kernel) (by decide) (by decide +kernel)
  obtain ⟨_,first,tail⟩ := trace.uncons
  obtain ⟨_,prefixSteps,rest⟩ := tail.split
  exact storage.extracted (storage.early prefixSteps (storage.copy first input₀)) rest

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
