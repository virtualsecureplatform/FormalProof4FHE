module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRotationBorrow

@[expose] public section
/-! Identify each copied scalar at the three layout-enabled rotation sites. -/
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
open Loop.Wiring.Prelude (mainConfig rotationConfig rotPath prePath rotPrior prePrior
  rotPath_ok prePath_ok rotEntryPCs preEntryPCs rotCfgPCs preCfgPCs rotEntry_ok preEntry_ok
  rotCfg_ok preCfg_ok)
variable {ad : StatementAdapters}
open Parents (Prepared)
open HayateRustUllbcStore (away)
def mainField (src ty k : Nat) := Place.field (.deref (.slot src ty) 2597) (.adt 47 none) k 533

theorem copied_config_field
    (ops : Locals i j mem after)
    (ref : mem (.localSlot src) = .pointer ptr none) (out : Loop.Wiring.Outer ptr)
    (loaded : ptr.load mem = some mainConfig)
    (size : k = 0 ∧ n = 1024 ∨ k = 1 ∧ n = 728)
    (away : apart i j off 1 src dst = true)
    (code : (source i j).map (fun b => (b.body.drop off).take 1) =
      some [.assign (.slot dst 533) (.use (.copy (mainField src ty k)) true)]) :
    after (.localSlot dst) = .bits n := by
  apply copied_word ops away code
  intro m held
  have arg := (held.slot_eq (List.mem_singleton_self src)).trans ref
  have pos : HayateRustUllbcHeap.address m (mainField src ty k) =
      some (ptr.field (.adt 47 none) k) := by
    simp only [mainField,HayateRustUllbcHeap.address,Addr.load,arg,
      Option.bind_eq_bind,Option.bind_some]
    rfl
  have live := (held.load (a₀ := ptr) out).trans loaded
  rw [HayateRustUllbcHeap.read,pos,Option.bind_eq_bind,Option.bind_some,Addr.load,live]
  rcases size with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

def rWord : Entry → Nat
  | .direct16 => 368
  | .batch => 521
  | .general17 => 673

def rCopies : Entry → List Nat
  | .direct16 => [368,369,370,371]
  | .batch => [521,522,523,524,525]
  | .general17 => [673,674,675,676,677]

def rType : Entry → Nat
  | .direct16 => 6837
  | .batch => 10808
  | .general17 => 23572

def rField : Entry → Nat
  | .direct16 => 11
  | _ => 8

def rHeight : Entry → Nat
  | .direct16 => 371
  | .batch => 525
  | .general17 => 677

structure RotationWords (v : Entry) (k : Nat) (mem : Heap) : Prop where
  ring : mem (.localSlot (rWord v)) = .bits 1024
  lwe : mem (.localSlot (rWord v+1)) = .bits 728
  digits : mem (.localSlot (rWord v+2)) = .bits 8
  height : mem (.localSlot (rHeight v)) = .bits 8
  single : v = .direct16 → k = 1
  gates : v ≠ .direct16 → mem (.localSlot (rWord v+3)) = .bits k

theorem RotationWords.kept (live : RotationWords v k mem)
    (saved : Loop.Wiring.Kept (rCopies v) mem after) : RotationWords v k after := by
  refine ⟨(saved.slot_eq (by cases v <;> decide)).trans live.ring,
    (saved.slot_eq (by cases v <;> decide)).trans live.lwe,
    (saved.slot_eq (by cases v <;> decide)).trans live.digits,
    (saved.slot_eq (by cases v <;> decide)).trans live.height,live.single,?_⟩
  intro many
  exact (saved.slot_eq (by cases v <;> decide)).trans (live.gates many)

theorem RotationBorrow.copied (start : RotationBorrow v k mem)
    (ops : Locals (rootBorrow true v true).path.method
      (rootBorrow true v true).path.borrow mem after) :
    RotationWords v k after := by
  obtain ⟨ptr,ref,out,loaded⟩ := start.ready.setup
  refine ⟨?_,?_,?_,?_,start.ready.single,?_⟩
  · exact copied_config_field (ty := rType v) (off := rField v)
      ops ref out loaded (.inl ⟨rfl,rfl⟩) (by cases v <;> rfl) (by cases v <;> rfl)
  · exact copied_config_field (ty := rType v) (off := rField v+2)
      ops ref out loaded (.inr ⟨rfl,rfl⟩) (by cases v <;> rfl) (by cases v <;> rfl)
  · exact copied_slot (off := rField v+4) ops start.ready.digits
      (by cases v <;> rfl) (by cases v <;> rfl)
  · exact copied_slot (off := match v with | .direct16 => 17 | _ => 16) ops start.height
      (by cases v <;> rfl) (by cases v <;> rfl)
  intro many
  exact copied_slot (off := 14) ops (start.ready.gates many)
    (by cases v <;> first | rfl | contradiction) (by cases v <;> first | rfl | contradiction)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
