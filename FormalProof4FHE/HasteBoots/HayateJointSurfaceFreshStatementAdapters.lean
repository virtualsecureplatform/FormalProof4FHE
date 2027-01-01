module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshMethodInputs

@[expose] public section
/-! Statement conversion interfaces expose the argument arity and both standard Result variants. -/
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

def gateVector (p : Addr) := p.field (.adt 14 none) 1

def wireWidth (mem : Heap) (xs : List Datum) : Option Nat := do
  let .pointer p none ← xs[0]? | none
  let .vector gates ← (gateVector p).load mem | none
  return gates.length

def nandWidth (_ : Heap) (xs : List Datum) : Option Nat := do
  let .pointer _ (some n) ← xs[1]? | none
  return n

inductive Conversion
  | ok (rows : List Datum)
  | error (err : Datum) (present : err.present = some err)

def Conversion.result (src : Nat) : Conversion → Datum
  | .ok rows => .data src (some 0) [.vector rows]
  | .error err _ => .data src (some 1) [err]

def conversion (src : Nat) (run : Heap → List Datum → Option Conversion) : PureFn :=
  fun mem xs => (run mem xs).map (Conversion.result src)

/-- A width law is needed only for successful conversions. The Aeneas
results for wired resolution and NAND mapping supply both laws. -/
structure StatementAdapters where
  wire : Heap → List Datum → Option Conversion
  nand : Heap → List Datum → Option Conversion
  wireRows : ∀ m args rs, wire m args = some (.ok rs) → wireWidth m args = some rs.length
  nandRows : ∀ m args rs, nand m args = some (.ok rs) → nandWidth m args = some rs.length

def derefVec : PureFn := fun mem xs => (Loop.StdLib.sliceView mem xs).map Reply.value

structure Adapts (lib : Imports S) (adapters : StatementAdapters) : Prop where
  resolve : Provides lib wired.id 2 (conversion 60 adapters.wire)
  convert : Provides lib v17.id 0 (conversion 51 adapters.nand)
  borrowed : Provides lib wired.id 10 derefVec
  forwarded : Provides lib v17.id 8 derefVec

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
