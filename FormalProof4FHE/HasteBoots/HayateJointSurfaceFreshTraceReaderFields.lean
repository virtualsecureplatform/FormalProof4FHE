module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTraceReaderRole

@[expose] public section
/-! The reader-aligned fields preserve the role invariants and expose the original batch visits. -/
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
theorem ReaderRole.rotation (run : ReaderRole machine point input true parts) :
    parts.digits = [] := by
  cases run with
  | singleRotation _ raw => exact raw.rotation
  | prefixed _ raw => exact raw.rotation
  | fused _ raw => exact raw.rotation

theorem ReaderRole.switch (run : ReaderRole machine point input false parts) :
    parts.lead = [] := by
  cases run with
  | singleKey _ raw => exact raw.switch
  | batchKey _ raw => exact raw.switch

theorem ReaderRole.batch (run : ReaderRole machine point input true parts)
    (many : input.api.kind ≠ .direct16) : parts.lead = [] := by
  cases run with
  | singleRotation => contradiction
  | prefixed _ raw => exact raw.batch many
  | fused _ raw => exact raw.batch many

theorem ReaderRole.fused_raw (run : ReaderRole machine point input true parts)
    (many : input.api.kind = .batch) : RecordedRole machine point input true parts := by
  cases run with
  | singleRotation one => rw [many] at one; contradiction
  | prefixed other => rw [many] at other; contradiction
  | fused _ raw => exact raw

theorem ReaderRole.key_raw (run : ReaderRole machine point input false parts)
    (many : input.api.kind ≠ .direct16) : RecordedRole machine point input false parts := by
  cases run with
  | singleKey => contradiction
  | batchKey _ raw => exact raw

theorem ReaderRole.single_product (run : ReaderRole machine point input b parts)
    (one : input.api.kind = .direct16) :
    FrameTape machine point input 25 (sessionIndex b) parts.shared := by
  cases run with
  | singleRotation _ _ product => exact product.2.body
  | singleKey _ _ product => exact product.2.body
  | fused eq => rw [one] at eq; contradiction
  | prefixed eq => rw [one] at eq; contradiction
  | batchKey => contradiction

theorem ReaderRole.single_turn (run : ReaderRole machine point input b parts)
    (one : input.api.kind = .direct16) :
    FrameTape machine point input 25 (sessionIndex b) parts.turn := by
  cases run with
  | singleRotation _ _ _ last => exact last.2.body
  | singleKey _ _ _ last => exact last
  | fused eq => rw [one] at eq; contradiction
  | prefixed eq => rw [one] at eq; contradiction
  | batchKey => contradiction

theorem ReaderRole.prefix_turn (run : ReaderRole machine point input true parts)
    (kind : input.api.kind = .general17) :
    FrameTape machine point input 25 0 parts.turn := by
  cases run with
  | singleRotation eq => rw [kind] at eq; contradiction
  | fused eq => rw [kind] at eq; contradiction
  | prefixed _ _ last => exact last.2.body

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
