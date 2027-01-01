module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshVersionConstant

@[expose] public section
/-! Successful evaluation compares the submitted protocol word with the inherited Rust global. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call Model Guard Expr)
open HayateRustMir (Method Tick Register SiteRef events Walk)
open HayateRustOperands (Journal Ready evaluate)
open HayateRustAvailable (Timely Timeline Available Needed)
open HayateRustDataFlow (Stable Mode)
open HayateRustSimulation (Permitted accepting)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α S : Type} {i j n fuel depth : Nat} {a c : Call α} {m : Model α}
    {reg : Journal α} {ref : SiteRef} {r : Register} {code : Method}
    {ticks before rest more : StepsOf α S} {g : Guard} {mode : Mode}
    {span : HayateRustRun.Span α S} {es : List Expr}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {pre ps tail : List (Passage S)}
open HayateRustFlow (Follows Event Plan)
open HayateRustRun (Line Across Effects)
open HayateRustCalls (Target)
open HayateRustSimulation (events_append events_test)
variable {D : Type} {mark : D} {ts : List (Tick D)} {pc : Option Nat}
    {es₀ : List (Line α S)} {e : Line α S}
open Erasure (Base State watch written)
open Logged (Router)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop : State α T}
    {point : Decode α (State α T)} {fx : Effects α S} {target : Target}
open HayateRustAccepted (Surface)
open HayateRustFlow (Stage)
variable {plan : HayateRustFlow.Plan} {st : Stage} {name : String}
    {em : Emission α (Base T)} {ts : List (Line α (State α T))}
open Loop.Wiring.Prelude (Radix Other)
open Cells (Services)
open Erasure (Book decorate)
variable {s : Surface} {svc : Services α T} {radix : Radix} {other : Other}
    {initial : Base T} {machine : Imports (State α T)}
open HayateRustVerifiers (role)
open HayateRustEntry (Entry)
variable {k l : Nat} {v : Entry}
open HayateRustUllbc (BasicBlock)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcRelocate (value push)
open Parents (Main InputKey Configuration Front ambient)
variable {packet : Datum} {after : Heap} {idx version : Nat}
open Loop.Wiring (Kept Outer)
open Loop.Wiring.Scratch (operation splitSteps locals_kept)
open HayateRustUllbcStore (replace)
open HayateRustUllbcMove (take)
open HayateRustUllbc (Place)
variable {slotTy ty decl gidx expected actual : Nat} {ptr : Addr}

def VersionStored (s : Surface) (packet : Datum) (n : Nat) :=
  n < 2^32 ∧ ∀ mem : Heap, ∀ idx, mem (.allocation idx) = packet →
    ((Parents.rotation s idx).field (.adt (Parents.tagFor s) none) 0).load mem =
      some (.bits n)

def releaseVersion : Surface → Nat
  | .direct16 | .batch16 => 16
  | .nand17 | .wired17 => 17

theorem main_frame (seen : Front s packet k (role true s.kind) mem) : Main packet s mem := by
  cases s with
  | direct16 => exact (seen.direct rfl).2
  | batch16 => exact (seen.fused rfl).2.1
  | nand17 | wired17 => exact (seen.prefixed rfl).2

theorem protocol_guard (boundary : Cells.Boundary lib) (safe : Parents.Foreign lib)
    (init : Parents.Seed entry.api entry.gates entry.heap packet k)
    (fixed : value push packet = packet)
    (field : VersionStored entry.api packet n)
    (word : Port.entered entry.api entry.gates entry.heap (.global (versionIndex entry.api)) =
      .bits (releaseVersion entry.api))
    (roleFrame : Entered lib pick entry (role true entry.api.kind)) :
    n = releaseVersion entry.api := by
  obtain ⟨fuel,depth,x,mem,xs,post,ans,y,a,ps,visited⟩ := roleFrame
  have main := main_frame (Parents.front_of_reach init safe fixed visited.1)
  have constant := reached_constant safe init fixed word visited.1
    (by cases entry.api <;> decide)
  obtain ⟨idx,cell,ptr⟩ := main.proof
  have external : Loop.Wiring.Outer (Parents.rotation entry.api idx) := by
    cases entry.api <;> intro d <;> exact nofun
  exact version_equal (version_code entry.api) ptr external (field.2 _ _ cell) constant
    field.1 (by cases entry.api <;> decide) (version_read boundary visited)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
