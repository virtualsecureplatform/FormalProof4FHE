module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTraceLink

@[expose] public section
/-! Use the actual packed-zero frames for the two direct products and the single and prefixed monomials. -/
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
inductive ReaderRole (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) : Bool → RoleTokens → Prop
  | singleRotation {p : RoleTokens} {x y : Window}
      (one : input.api.kind = .direct16)
      (raw : RecordedRole machine point input true p)
      (product : LinkedReader machine point input true .direct16
        (roleSites true .direct16).product (directAt true) (directTrack true) p.shared x)
      (last : LinkedReader machine point input true .direct16
        (roleSites true .direct16).last 214 monoTrack p.turn y) :
      ReaderRole machine point input true ((p.productAt x).monoAt y)
  | singleKey {p : RoleTokens} {x : Window}
      (one : input.api.kind = .direct16)
      (raw : RecordedRole machine point input false p)
      (product : LinkedReader machine point input false .direct16
        (roleSites false .direct16).product (directAt false) (directTrack false) p.shared x)
      (last : FrameTape machine point input 25 1 p.turn) :
      ReaderRole machine point input false (p.productAt x)
  | fused {p : RoleTokens} (many : input.api.kind = .batch)
      (raw : RecordedRole machine point input true p) :
      ReaderRole machine point input true p
  | prefixed {p : RoleTokens} {x : Window}
      (other : input.api.kind = .general17)
      (raw : RecordedRole machine point input true p)
      (last : LinkedReader machine point input true .general17
        (roleSites true .general17).last 279 prefixTrack p.turn x) :
      ReaderRole machine point input true (p.prefixAt x)
  | batchKey {p : RoleTokens}
      (many : input.api.kind ≠ .direct16)
      (raw : RecordedRole machine point input false p) :
      ReaderRole machine point input false p

set_option maxHeartbeats 39000000 in
theorem reader_role
    (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (raw : RecordedRole (monitored table obj setup w device) (decode table point) input b parts) :
    ∃ adjusted, ReaderRole (monitored table obj setup w device) (decode table point)
      input b adjusted ∧ adjusted.all = parts.all := by
  by_cases one : input.api.kind = .direct16
  · obtain ⟨x,product⟩ := RoleChild.linked (directTrack b) boundary ok routing
      (raw.shared_child boundary one)
    cases b with
    | true =>
      obtain ⟨y,turn⟩ := RoleChild.linked monoTrack boundary ok routing
        (raw.last_child (j := 214) boundary one (by decide +kernel) rfl)
      exact ⟨_,.singleRotation one raw product turn,
        (RoleTokens.mono_all (parts := parts.productAt x) turn.1.1).trans
          (RoleTokens.product_all product.1.1)⟩
    | false =>
      exact ⟨_,.singleKey one raw product (raw.extraction boundary one),
        RoleTokens.product_all product.1.1⟩
  cases b with
  | false => exact ⟨_,.batchKey one raw,rfl⟩
  | true =>
    cases kind : input.api.kind with
    | direct16 => contradiction
    | batch => exact ⟨_,.fused kind raw,rfl⟩
    | general17 =>
      obtain ⟨x,turn⟩ := RoleChild.linked prefixTrack boundary ok routing
        (raw.last_child (j := 279) boundary kind (by decide +kernel) rfl)
      exact ⟨_,.prefixed kind raw turn,RoleTokens.prefix_all (raw.batch one) turn.1.1⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
