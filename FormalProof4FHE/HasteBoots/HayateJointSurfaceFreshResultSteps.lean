module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStatementAdapters

@[expose] public section
/-! Evaluate Result::branch on both helper returns, including error propagation. -/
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

def adapterId (wires : Bool) := if wires then wired.id else v17.id
def resultDecl (wires : Bool) := if wires then 60 else 51
def branchPc (wires : Bool) := if wires then 4 else 2
def inspectPc (wires : Bool) := if wires then 6 else 4
def extractPc (wires : Bool) := if wires then 7 else 5
def flowDecl (wires : Bool) := if wires then 57 else 50

def flowDatum (wires : Bool) : Conversion → Datum
  | .ok rs => .data (flowDecl wires) (some 0) [.vector rs]
  | .error err _ => .data (flowDecl wires) (some 1)
      [.data (if wires then 58 else 36) (some 1) [err]]

theorem branch_return (tr : Transition lib (adapterId wires) (branchPc wires) mem after)
    (slot : mem (.localSlot 8) = r.result (resultDecl wires)) :
    after (.localSlot 7) = flowDatum wires r := by
  apply tr.observed
  intro x fuel depth
  rw [←overwrite slot]
  cases r with
  | ok rs => cases wires <;> rfl
  | error err nz =>
    cases err <;> try contradiction
    all_goals cases wires <;> rfl

theorem inspect_return (tr : Transition lib (adapterId wires) (inspectPc wires) mem after)
    (slot : mem (.localSlot 7) = flowDatum wires r) :
    after (.localSlot 7) = flowDatum wires r := by
  apply tr.observed
  intro x fuel depth
  rw [←overwrite slot]
  cases r <;> cases wires <;> rfl

theorem extract_return (tr : Transition lib (adapterId wires) (extractPc wires) mem after)
    (slot : mem (.localSlot 7) = flowDatum wires r) :
    ∃ rs, r = .ok rs ∧ after (.localSlot 6) = .vector rs := by
  cases r with
  | ok rs =>
    refine ⟨rs,rfl,tr.observed ?_⟩
    intro x fuel depth
    rw [←overwrite slot]
    cases wires <;> rfl
  | error err nz =>
    obtain ⟨p,_,_,valid,pc,rfl,_⟩ := tr
    have exec : (source (adapterId wires) (extractPc wires)).bind
        (fun b => localSteps b.body p.mem) = some p.middle := by
      rw [←pc,valid.hit,Option.bind_some,valid.localRun]
    rw [←overwrite slot] at exec
    have no : (source (adapterId wires) (extractPc wires)).bind
        (fun b => localSteps b.body (HayateRustUllbcStore.replace p.mem (.localSlot 7)
          (flowDatum wires (.error err nz)))) = none := by cases wires <;> rfl
    rw [no] at exec
    contradiction

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
