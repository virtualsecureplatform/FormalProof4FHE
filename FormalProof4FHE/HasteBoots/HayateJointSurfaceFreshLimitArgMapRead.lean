module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitArgMapping

@[expose] public section
/-! Link the canonicalization call to its real request slice and result payload. -/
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

theorem CanonicalMap.result (service : CanonicalMap lib)
    (tr : Transition lib 24 7 mem after) (start : RegisteredRequests 11 mem)
    (ok : after (.localSlot 10) = .data 751 (some 0) [payload]) :
    ∃ rows, payload = .vector rows ∧ RequestShape rows := by
  obtain ⟨ℓ,n,ptr,stored⟩ := start
  obtain ⟨p,_,_,valid,here,rfl,rfl⟩ := tr
  obtain ⟨ev,hit,_,sent,_,result⟩ := Loop.produced (i := 24) (j := 7) (d := 10) (fn := 1711)
    (by decide +kernel) valid here
  obtain ⟨m,prepared⟩ := prepared_at valid here hit
  have arg := ((prepared.ops.kept (keep := [11]) (by decide +kernel)).slot_eq
    List.mem_cons_self).trans ptr
  have checked := service _ _ _ _ _ sent
  rw [←result,ok] at checked
  exact mapped_shape checked ((prepared.moved 0 11 (by decide +kernel)).trans (congrArg some arg))
    (stored.preserved ((prepared.saved [] (by decide +kernel)).allocations ℓ))

def requestPrelude := [2,4,6]

structure MapStorage (lib : Imports S) : Prop where
  clean : lib.cleanup = Parents.discard
  setup : ∀ j ∈ 0 :: requestPrelude, ImportAt lib 24 j false [11]
  result : CanonicalMap lib

theorem MapStorage.copy (storage : MapStorage lib)
    (tr : Transition lib 24 0 mem after) (input₀ : RegisteredRequests 4 mem) :
    RegisteredRequests 11 after := by
  obtain ⟨ℓ,n,ptr,cell⟩ := input₀
  obtain ⟨m,ops,saved⟩ := ImportAt.exit (storage.setup 0 (by decide)) storage.clean tr
    (by decide +kernel)
  have copy := ops.slice (lo := 68) (dst := 11) (a := 29056) (b := 19642) (c := 533)
    (e := 46642) ptr (by decide +kernel) rfl
  exact ⟨ℓ,n,(saved.slot_eq List.mem_cons_self).trans copy,
    cell.preserved ((saved.allocations ℓ).trans ((ops.kept (keep := [])
      (by decide +kernel)).allocations ℓ))⟩

theorem unchanged_import (tr : Transition lib i j mem after)
    (clean : lib.cleanup = Parents.discard) (safe : ImportAt lib i j false keep)
    (ok : plainBlock keep i j = true) :
    Loop.Wiring.Kept keep mem after := by
  obtain ⟨body,loans⟩ := Bool.and_eq_true_iff.mp ok
  exact (shield_transition tr safe clean (no_loans loans) body).kept

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
