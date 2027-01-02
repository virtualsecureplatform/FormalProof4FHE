module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderKeySwitch

@[expose] public section
/-! Certify the consecutive steps from normalization and context computation to each header. -/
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
open Parents (mainAddress switchAddress atCell Pass)
open NativeRootMessage (Digest)
open HayateRustUllbcHeap (Root)
open HayateSetupBytes (Roots Switching)
variable {front : Bool} {pub : HayateSetupBytes.Setup} {sw : Switching}
    {ren : Root → Root} {bucket : Heap} {fields₀ : HeaderData}
open Parents (localPointer transfer Slicing)
variable {pre : Bool} {m₀ : Heap}
open Loop.Wiring.Scratch (operation locals_kept)
open Loop.Wiring.Prelude (leavesSafe safe_leave)
variable {pcs : List Nat} {m mid : Heap} {ev₀ : Receipt} {h : HeaderSite}

def headerPrior : Nat → Incoming
  | 5 => fun
    | 76 => some 75
    | 78 => some 76
    | 80 => some 78
    | 81 => some 80
    | 82 => some 81
    | 84 => some 82
    | 88 => some 84
    | 93 => some 88
    | 97 => some 93
    | 99 => some 97
    | _ => none
  | 6 => fun
    | 89 => some 87
    | 92 => some 89
    | 96 => some 92
    | 101 => some 96
    | 104 => some 101
    | _ => none
  | 7 => fun
    | 114 => some 112
    | 117 => some 114
    | 120 => some 117
    | 123 => some 120
    | 125 => some 123
    | 129 => some 125
    | 136 => some 129
    | 142 => some 136
    | 146 => some 142
    | 149 => some 146
    | _ => none
  | 20 => fun
    | 98 => some 96
    | 100 => some 98
    | 102 => some 100
    | 104 => some 102
    | 107 => some 104
    | _ => none
  | 58 => binderRoute
  | _ => fun _ => none

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 106000 in
theorem header_unique (i : Nat) (used : i ∈ [5,6,7,20,58]) :
    uniqueFrom i (headerPrior i) = true := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def contextPC : Entry → Nat
  | .direct16 => 88
  | .batch => 92
  | .general17 => 136

def contextTail : Entry → List Nat
  | .direct16 => [93,97]
  | .batch => [96,101]
  | .general17 => [142,146]

def stagedSlots : Entry → List Nat
  | .direct16 => [109,82]
  | .batch => [157,155,142]
  | .general17 => [178,175,177,148]

def stagedKey (v : Entry) := (stagedSlots v).headD 0

def safeContext (v : Entry) :=
  let i := role true v
  (source i (contextPC v)).any (fun b => leavesSafe (stagedSlots v) i (contextPC v) b.exit) &&
  (contextTail v).all (Loop.Wiring.Prelude.clear (stagedSlots v) i) &&
  (source i (headerPC true v)).any fun b =>
    (b.body.take (headerSite true v).pack).all (operation (stagedSlots v))

theorem safe_context (v : Entry) : safeContext v = true := by cases v <;> decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
