module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitArgIssue

@[expose] public section
/-! A successful canonicalization preserves the list of source widths, including duplicates. -/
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

def requestWidths (mem : Heap) (xs : List Datum) : Option (List (Option Nat)) := do
  let .pointer a (some n) ← xs[0]? | none
  let .vector requests ← a.load mem | none
  if requests.length = n then some (requests.map requestWidth) else none

/-- This check refers only to the foreign inputs and output. It does not
impose a maximum on the length or on the source count of any request. -/
def mapsRequests (mem : Heap) (xs : List Datum) : Datum → Bool
  | .data 751 (some 0) [.vector requests] =>
      requestWidths mem xs == some (requests.map requestWidth)
  | .data 751 (some 1) [_] => true
  | _ => false

def CanonicalMap (lib : Imports S) :=
  ∀ x m q ans y, lib.foreign 24 7 x m q = some (ans,y) →
    mapsRequests m q.values ans.value = true

theorem RequestShape.widths (shape : RequestShape rows)
    (same : rows.map requestWidth = cols.map requestWidth) : RequestShape cols := by
  have equal := congrArg List.length same
  rw [List.length_map,List.length_map] at equal
  refine ⟨equal ▸ shape.1,?_⟩
  intro row h
  have width := List.mem_map_of_mem (f := requestWidth) h
  rw [←same] at width
  obtain ⟨_,member,eq⟩ := List.mem_map.mp width
  rw [←eq]
  exact shape.2 _ member

theorem mapped_shape (valid : mapsRequests mem xs (.data 751 (some 0) [payload]) = true)
    (sent : xs[0]? = some (.pointer (.root (.allocation ℓ)) (some n)))
    (stored : RequestCell (.allocation ℓ) n mem) :
    ∃ ys, payload = .vector ys ∧ RequestShape ys := by
  obtain ⟨rows,read,rfl,shape⟩ := stored
  cases payload <;> try contradiction
  simp only [mapsRequests,requestWidths,sent,Option.bind_eq_bind,Option.bind_some,
    Addr.load,read,Datum.present,ite_true,beq_iff_eq,Option.some.injEq] at valid
  exact ⟨_,rfl,shape.widths valid⟩

def RegisteredRequests (d : Nat) (mem : Heap) :=
  ∃ ℓ n, mem (.localSlot d) = .pointer (.root (.allocation ℓ)) (some n) ∧
    RequestCell (.allocation ℓ) n mem

theorem RegisteredRequests.kept (valid : RegisteredRequests d mem)
    (kept : Loop.Wiring.Kept [d] mem after) : RegisteredRequests d after := by
  obtain ⟨ℓ,n,ptr,cell⟩ := valid
  exact ⟨ℓ,n,(kept.slot_eq List.mem_cons_self).trans ptr,cell.preserved (kept.allocations ℓ)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
