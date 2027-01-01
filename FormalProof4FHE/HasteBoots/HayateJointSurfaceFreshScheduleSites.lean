module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPortLocated

@[expose] public section
/-! Record the three slice operands and the five Rust sites that inspect the schedule result. -/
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
variable {m₁ m₂ m₃ m₄ m₅ m₆ : Heap} {err : Datum}

structure SliceRef where
  ptr : Addr
  size : Nat

def SliceRef.arg (r : SliceRef) := Datum.pointer r.ptr (some r.size)

structure ScheduleRefs where
  roots : SliceRef
  stages : SliceRef
  layouts : SliceRef

def ScheduleRefs.values (r : ScheduleRefs) := [r.roots.arg,r.stages.arg,r.layouts.arg]
def ScheduleRefs.tuple (r : ScheduleRefs) := Datum.tuple r.values
def ScheduleRefs.success (r : ScheduleRefs) := Datum.data 180 (some 0) [r.tuple]
def scheduleError := Datum.data 180 (some 1) [.tuple []]

structure ScheduleRefs.Sent (r : ScheduleRefs) (args : List Datum) : Prop where
  roots : args[9]? = some r.roots.arg
  stages : args[10]? = some r.stages.arg
  layouts : args[11]? = some r.layouts.arg

def ScheduleMethod (f : PureFn) :=
  ∀ mem args out, f mem args = some out →
    ∃ r : ScheduleRefs, r.Sent args ∧ (out = scheduleError ∨ out = r.success)

inductive ScheduleSite where
  | direct | fused | prefixed | singleKey | batchKey

structure SchedulePath where
  method : Nat
  check : Nat
  adjust : Nat
  branch : Nat
  inspect : Nat
  extract : Nat
  slot : Nat
  roots : Nat
  forward : Nat

def ScheduleSite.path : ScheduleSite → SchedulePath
  | .direct => ⟨5,276,278,281,285,288,367,362,297⟩
  | .fused => ⟨6,378,382,386,390,394,520,514,397⟩
  | .prefixed => ⟨7,529,533,537,540,543,672,666,546⟩
  | .singleKey => ⟨19,288,289,290,291,292,347,343,297⟩
  | .batchKey => ⟨20,378,380,381,382,383,529,524,385⟩

def ScheduleSite.mapped : ScheduleSite → Nat
  | .singleKey | .batchKey => 611
  | _ => 179

def ScheduleSite.flow : ScheduleSite → Nat
  | .singleKey | .batchKey => 610
  | _ => 178

def ScheduleSite.residual : ScheduleSite → Nat
  | .singleKey | .batchKey => 583
  | _ => 36

def ScheduleSite.stopped (site : ScheduleSite) (e : Datum) :=
  Datum.data site.flow (some 1) [.data site.residual (some 1) [e]]

structure ScheduleSite.Steps (site : ScheduleSite) (lib : Imports S)
    (m₁ m₂ m₃ m₄ m₅ m₆ : Heap) : Prop where
  call : Transition lib site.path.method site.path.check m₁ m₂
  adjust : Transition lib site.path.method site.path.adjust m₂ m₃
  branch : Transition lib site.path.method site.path.branch m₃ m₄
  inspect : Transition lib site.path.method site.path.inspect m₄ m₅
  extract : Transition lib site.path.method site.path.extract m₅ m₆

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
