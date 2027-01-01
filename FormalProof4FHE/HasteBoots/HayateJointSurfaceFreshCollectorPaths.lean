module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshParameterMethod

@[expose] public section
/-! Recover the vector borrow blocks immediately preceding all five commitment collectors. -/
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
variable {m₁ m₂ m₃ m₄ m₅ m₆ : Heap} {err : Datum} {f : PureFn}
variable {bs : BorrowSite} {s : ScheduleSite} {fn : Nat} {rows : List Datum}
open Loop.Wiring.Prelude (ReadOnly clear)
variable {q : Passage S} {m₇ : Heap}
variable {e : Receipt} {z : Heap} {rs : ScheduleRefs}
open HayateRustVerifiers (role)
variable {b : Bool} {v : Entry} {r : Passage S}
variable {idx : Nat} {w : Heap}
open Parents (Nested ambient outer_push Foreign Existing walk_kept retain)
open Loop.Wiring.Prelude (Walk Other)
open HayateRustUllbcEffects (base)
variable {a₀ a₁ : Addr} {origin : Heap} {api : Surface} {ℓ : Nat} {num : Option Nat}
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)
open HayateRustUllbcStore (replace root_eq)
variable {src dst tmp off ty ty' : Nat} {place : Place}
open Loop.Wiring.Prelude (Radix GateSlice)
open Loop (indexAt countWith)
open Parents (Main rotation switching Front)
variable {solo : Bool} {packet : Datum} {radix : Radix} {other : Other}
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
def ScheduleSite.collectPC : ScheduleSite → Nat
  | .direct => 254
  | .fused => 325
  | .prefixed => 428
  | .singleKey => 282
  | .batchKey => 365

def ScheduleSite.inputs : ScheduleSite → List Nat
  | .direct => [245,249,252]
  | .fused => [314,318,321,323]
  | .prefixed => [410,417,423]
  | .singleKey => [273,277,280]
  | .batchKey => [356,360,363]

def ScheduleSite.collectPrior : ScheduleSite → Incoming
  | .direct,254 => some 252
  | .direct,252 => some 249
  | .direct,249 => some 245
  | .fused,325 => some 323
  | .fused,323 => some 321
  | .fused,321 => some 318
  | .fused,318 => some 314
  | .prefixed,428 => some 423
  | .prefixed,423 => some 417
  | .prefixed,417 => some 410
  | .singleKey,282 => some 280
  | .singleKey,280 => some 277
  | .singleKey,277 => some 273
  | .batchKey,365 => some 363
  | .batchKey,363 => some 360
  | .batchKey,360 => some 356
  | _,_ => none

def ScheduleSite.startPC (s : ScheduleSite) := s.inputs.headD 0

set_option maxHeartbeats 68000000 in
theorem collect_prior (s : ScheduleSite) :
    uniqueFrom s.path.method s.collectPrior = true := by cases s <;> decide +kernel

theorem collect_walk
    (hit : Before lib s.path.method s.collectPC origin mem) :
    ∃ start, Before lib s.path.method s.startPC origin start ∧
      Walk lib s.path.method s.inputs start mem :=
  hit.segment (collect_prior s) (by cases s <;> decide) (by cases s <;> rfl)

def VectorLoans (lib : Imports S) :=
  ∀ s : ScheduleSite, ∀ j ∈ s.inputs, ReadOnlyAt lib s.path.method j derefVec

def vectorLoan : Nat → Nat → Option PureFn
  | 42,16 | 60,16
  | 5,245 | 5,249 | 5,252
  | 6,314 | 6,318 | 6,321 | 6,323
  | 7,410 | 7,417 | 7,423
  | 19,273 | 19,277 | 19,280
  | 20,356 | 20,360 | 20,363 => some derefVec
  | _,_ => none

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
