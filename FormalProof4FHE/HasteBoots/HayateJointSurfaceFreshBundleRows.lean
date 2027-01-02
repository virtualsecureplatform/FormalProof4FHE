module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshKeyReach

@[expose] public section
/-! Track the number of logical rows in the main profile role across calls and fresh writes. -/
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
/-- Address of a role inside the four-element profile array. -/
def profileRole (bundle : Addr) (idx : Nat) : Addr :=
  (bundle.field (.adt 0 none) 1).element idx

def profileGeometry (ptr : Addr) : Addr := ptr.field (.adt 1 none) 0

structure RoleRows (mem : Heap) (ptr : Addr) (num : Option Nat) : Prop where
  outer : Loop.Wiring.Outer ptr
  rows : ∃ geo, (profileGeometry ptr).load mem = some geo ∧
    geometryRows geo = some (rowsReply num)

def BundleRows (mem : Heap) (num : Option Nat) :=
  ∃ addr, mem (.localSlot 1) = .pointer addr none ∧ RoleRows mem (profileRole addr 0) num

theorem geometry_push (ok : geometryRows raw = some (rowsReply num)) :
    geometryRows (value push raw) = some (rowsReply num) := by
  unfold geometryRows at ok
  split at ok <;> first | contradiction | exact ok

theorem RoleRows.enter (rows : RoleRows mem ptr num) (copy : ambient k mem after) :
    RoleRows after (migrate push ptr) num := by
  obtain ⟨geo,h,out⟩ := rows.rows
  exact ⟨outer_push _,value push geo,copy.load (a₀ := profileGeometry ptr) rows.outer h,geometry_push out⟩

theorem RoleRows.existing (rows : RoleRows mem ptr num) (saved : Existing mem after) :
    RoleRows after ptr num := by
  obtain ⟨geo,h,out⟩ := rows.rows
  exact ⟨rows.outer,geo,saved.load (a₀ := profileGeometry ptr) rows.outer h,out⟩

theorem RoleRows.query (rows : RoleRows mem ptr num) :
    liftQuery mem [.pointer ptr none] = some (rowsReply num) := by
  obtain ⟨geo,h,out⟩ := rows.rows
  change ((profileGeometry ptr).load mem).bind geometryRows = _
  rw [h]
  exact out

/-- A property of the parameter bundle preserved by a Rust call with fresh local storage. -/
structure BundleFact where
  holds : Heap → Addr → Prop
  enter : ∀ {i mem after ptr}, holds mem ptr → ambient i mem after →
    holds after (migrate push ptr)

def BundleFact.input (prop₀ : BundleFact) (mem : Heap) :=
  ∃ addr, mem (.localSlot 1) = .pointer addr none ∧ prop₀.holds mem addr

def rowFact (num : Option Nat) : BundleFact where
  holds m addr := RoleRows m (profileRole addr 0) num
  enter h copy := h.enter copy

variable {prop₀ : BundleFact}

theorem BundleFact.initial (data : prop₀.holds mem (.root (.allocation 0)))
    (api : Surface) (n : Nat) : prop₀.input (Port.entered api n mem) := by
  have first : ambient (rootId api) mem (Port.initial api n mem) :=
    ⟨mem,Port.arguments api n,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩
  have second : ambient api.id (Port.initial api n mem) (Port.entered api n mem) :=
    ⟨Port.initial api n mem,Port.forwarded api n,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩
  exact ⟨.root (.allocation 3),by cases api <;> rfl,prop₀.enter (prop₀.enter data first) second⟩

theorem bundle_input (rows : RoleRows mem (profileRole (.root (.allocation 0)) 0) num)
    (api : Surface) (n : Nat) : BundleRows (Port.entered api n mem) num :=
  BundleFact.initial (prop₀ := rowFact num) rows api n

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
