module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTracePrefix

@[expose] public section
/-! Follow each decomposition call through its direct or stacked verifier to the inner GKR algebra. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

open HayateRustCalls (Call Value Target)
open HayateRustMir (events Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open HayateRustFlow (Follows Event Plan Stage)
open HayateRustRun (Line Across Effects)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open HayateRustTokens (Token)

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Erasure (Base State watch written)
open Logged (Router)
variable {α T : Type} {i j n k l fuel depth : Nat} {a c : Call α}
    {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop mid : State α T}
    {target : Target} {name : String} {em : Emission α (Base T)}
    {ts es : List (Line α (State α T))} {q : Line α (State α T)}
    {machine : Imports (State α T)} {us vs : List Token}
variable {point : Decode α (State α T)} {input : Input α (State α T)}
    {path : List (Passage (State α T))} {p : Passage (State α T)} {ref : SiteRef}
    {mem post : Heap} {xs : List Datum} {ans : Reply} {ev : Receipt}
open HayateRustSeries (flatten)
variable {plan : HayateRustFlow.Plan} {g : Visitor}
    {total transcript : Nat} {tail : List Datum}
    {select : Nat → Bool}
open Loop.Wiring.Prelude (Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open HayateRustVerifiers (role)
open HayateRustEntry (Entry)
variable {v : Entry} {b : Bool} {packet : Datum} {radix : Radix} {other : Other}
    {pin : Nat} {parts : RoleTokens} {sites : RoleSites}
variable {f : Focus} {sectionAt inner outer : Window}
open Caller.Messages (turnList)
variable {frames : Fin total → Window} {raw : RoleTokens}
    {span : HayateRustRun.Span α (State α T)}
variable {r : GateWindows total}
def lookupWrapper (b : Bool) : Entry → Nat
  | .direct16 => if b then 13 else 15
  | _ => if b then 14 else 16

def algebraFor : Entry → Nat
  | .direct16 => 23
  | _ => 24

def lookupBlock : Bool → Entry → Nat
  | true, .direct16 => 168
  | true, .batch => 227
  | true, .general17 => 251
  | false, .direct16 => 175
  | false, _ => 278

def lookupTrack : (b : Bool) → (v : Entry) → Descent (lookupWrapper b v) (algebraFor v)
  | true, .direct16 => .next .rotationPair (.next .columnLookup (.self 23))
  | false, .direct16 => .next .switchSingle (.next .columnLookup (.self 23))
  | true, .batch | true, .general17 => .next .rotationBatch (.next .stackLookup (.self 24))
  | false, .batch | false, .general17 => .next .switchBatch (.next .stackLookup (.self 24))

set_option maxHeartbeats 48000000 in
theorem lookup_target (b : Bool) (v : Entry) :
    Located (role b v) (roleSites b v).lookup (lookupBlock b v) ∧
    ((library (role b v)).sites (roleSites b v).lookup).target = .body (lookupWrapper b v) := by
  cases b <;> cases v <;> exact ⟨by decide +kernel,rfl⟩

theorem RecordedRole.lookup_frame (boundary : Cells.Boundary machine)
    (run : RecordedRole machine point input b parts) :
    FrameTape machine point input (lookupWrapper b input.api.kind) (sessionIndex b) parts.lookup := by
  obtain ⟨_,_,_,_,_,_,_,_,a,path,visit,valid,rfl⟩ := run
  let v := input.api.kind
  let es := frameEvents point (role b v) a path
  have live := (section_members (roleSites b v) es).2.2.2.2.1
  have nz : (roleSites b v).lookup ≠ 0 := by cases b <;> cases v <;> decide
  obtain ⟨q,seen,num,eq⟩ := valid.2.2.2.2.1.event live nz (sessionIndex b)
  change FrameTape _ _ _ _ _ ((sections (roleSites b v) es).lookup.tokens (sessionIndex b))
  rw [eq]
  have ⟨loc,link⟩ := lookup_target b v
  rw [←num] at loc link
  exact child_output boundary visit seen loc link _

theorem ReaderRole.lookup_frame (boundary : Cells.Boundary machine)
    (run : ReaderRole machine point input b parts) :
    FrameTape machine point input (lookupWrapper b input.api.kind) (sessionIndex b) parts.lookup := by
  cases run with
  | singleRotation _ raw | singleKey _ raw | fused _ raw | prefixed _ raw | batchKey _ raw =>
    have seen := raw.lookup_frame boundary
    exact seen

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
