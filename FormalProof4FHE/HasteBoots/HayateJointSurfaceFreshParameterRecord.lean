module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBundleReach

@[expose] public section
/-! Construct the borrowed parameter record and identify its coefficients field in the called frame. -/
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
def rolePointer (ptr : Addr) (idx : Nat) : Datum :=
  .pointer (profileRole ptr idx) none

/-- Field order of classical::parameters and its nested final-stage record. -/
def parameterRecord (ptr : Addr) : Datum :=
  let main := rolePointer ptr 0
  let helper := rolePointer ptr 1
  let key := rolePointer ptr 2
  let last := rolePointer ptr 3
  .data 43 none [main,main,main,main,main,helper,.array [main,main,main,main],main,
    .data 91 none [key,key,key,key,key,last]]

def parameterReader : PureFn := fun _ args =>
  match args with
  | [.pointer ptr none] => some (parameterRecord ptr)
  | _ => none

def parameterMethod : Nat → Nat → Option PureFn
  | 0,48 | 1,48 | 4,48 => some parameterReader
  | _,_ => none

def ParameterMethods (lib : Imports S) :=
  ∀ i, i = 0 ∨ i = 1 ∨ i = 4 → ReadOnlyAt lib i 48 parameterReader

def coefficients (ptr : Addr) := ptr.field (.adt 43 none) 0

def ParameterRows (mem : Heap) (num : Option Nat) :=
  ∃ addr ptr, mem (.localSlot 1) = .pointer addr none ∧ Loop.Wiring.Outer addr ∧
    (coefficients addr).load mem = some (.pointer ptr none) ∧ RoleRows mem ptr num

theorem ParameterRows.existing (data : ParameterRows mem num) (kept : Existing mem after) :
    ParameterRows after num := by
  obtain ⟨addr,ptr,ref,out,h,rows⟩ := data
  exact ⟨addr,ptr,kept.parameters.trans ref,out,kept.load (a₀ := coefficients addr) out h,
    rows.existing kept⟩

theorem parameter_frame (rows : RoleRows mem (profileRole ptr 0) num)
    (copy : ambient k mem after)
    (stored : after (.allocation 102) = value push (parameterRecord ptr))
    (ref : after (.localSlot 1) = .pointer (.root (.allocation 102)) none) :
    ParameterRows after num := by
  refine ⟨.root (.allocation 102),_,ref,fun _ => nofun,?_,rows.enter copy⟩
  rw [coefficients,Addr.load,Addr.load,stored]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
