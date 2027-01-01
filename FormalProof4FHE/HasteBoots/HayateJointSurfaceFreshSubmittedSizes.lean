module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateFrames

@[expose] public section
/-! Read both cardinality tests from the submitted packet on the actual successful call chain. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open HayateRustEntry (Entry)
open HayateRustAccepted (Surface)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α S : Type} {i j n k l dst fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S} {s : Surface}
    {x y : S} {mem post first after : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {v : Entry}
open Parents (Before)
open Loop (Incoming uniqueFrom)
open Loop.Wiring.Prelude (Transition)
variable {back : Incoming}
open HayateRustUllbc (BasicBlock)
open HayateRustUllbcExit (readBits)
open HayateRustUllbcHeap renaming Address → Addr
open Loop.Wiring.Prelude (Walk)
open Parents (batchPrior walk_kept Foreign)
open Loop.Wiring (Kept Outer)
variable {slot ty yes : Nat}
open Parents (Front atCell Seed)
open HayateRustUllbcRelocate (value push)
variable {packet ident : Datum} {idx : Nat}
open Loop.Wiring (Wired)
open HayateRustUllbcCall (Request)
variable {ptr : Addr} {req : Request}
open Cells (Services Choice)
open Erasure (State Base instrument)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open Loop.Wiring.Prelude (Radix Other)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {svc : Services α T}
    {radix : Radix} {other : Other} {start stop : State α T}
variable {note : Erasure.Annotation α T} {func : PureFn}
open Parents (Locals carries keeps moved_slot)
open Loop.Wiring.Prelude (GateSlice Walk)
open Loop.Wiring.Scratch (locals_kept prepared_kept)
open Loop (overwrite)
variable {keep : List Nat} {rows : List Datum} {wiredInput : Bool}
    {fn d : Nat} {e : Datum}
variable {ad : StatementAdapters} {r : Conversion} {wires : Bool}
    {mid : Heap}
open Parents (Nested Front)
open HayateRustUllbcRelocate renaming address → migrate

theorem size_checks (boundary : Cells.Boundary lib) (safe : Foreign lib) (service : Adapts lib ad)
    {radix : Radix} {other : Other} (std : Loop.Wiring.Prelude.Methods lib radix other)
    (init : Parents.Seed entry.api entry.gates entry.heap packet k)
    (fixed : value push packet = packet) (program : GateInput entry.api entry.gates entry.heap)
    (small : k ≤ 1024)
    (counted : entry.api ≠ .direct16 → Parents.Counted packet entry.api n)
    (declared : entry.api.kind = .general17 → Declared entry.api packet d)
    (started : Entered lib pick entry (HayateRustVerifiers.role true entry.api.kind)) :
    (entry.api ≠ .direct16 → n = k) ∧ (entry.api.kind = .general17 → d = k) := by
  obtain ⟨fuel,depth,x,mem,xs,post,ans,y,a,ps,visit⟩ := started
  have front := Parents.front_of_reach init safe fixed visit.1
  have main := main_frame front
  have fit : k < 2^64 := by omega
  cases api : entry.api <;> rw [api] at visit main counted declared front
  · exact ⟨fun h => (h rfl).elim,fun h => nomatch h⟩
  · have len := fused_rows boundary std fit visit
      (main.counted (counted (by decide)) rfl) (front.fused rfl).2.2
    exact ⟨fun _ => len,fun h => nomatch h⟩
  all_goals
    have arg := reached_lengths safe service init fixed program visit.1
    have len := prefix_rows boundary std fit visit (main.counted (counted (by decide)) rfl) arg
    have num := prefix_declared boundary std fit visit main (declared rfl) arg
    exact ⟨fun _ => len,fun _ => num⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
