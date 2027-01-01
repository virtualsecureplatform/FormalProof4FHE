module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshConversionInputs

@[expose] public section
/-! The two Vec::deref calls borrow the successful conversion without changing its size. -/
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

theorem conversion_rows (result : ConvertedAt wires mem k)
    (path : Walk lib (adapterId wires) [branchPc wires,inspectPc wires,extractPc wires] mem after) :
    ∃ rs, after (.localSlot 6) = .vector rs ∧ rs.length = k := by
  obtain ⟨r,reply,width⟩ := result
  obtain ⟨m,branch,tail⟩ := path.uncons
  obtain ⟨m',inspect,rest⟩ := tail.uncons
  obtain ⟨rs,ok,store⟩ := extract_return rest.single
    (inspect_return inspect (branch_return branch reply))
  exact ⟨rs,store,width _ ok⟩

theorem conversion_slice (tr : Transition lib i j mem after)
    (installed : Provides lib i j derefVec) (pc : Loop.producer i j = some (d,fn))
    (free : keeps [6] i j = true) (move : carries i j 0 slot = true)
    (held : mem (.localSlot 6) = .vector rows)
    (loc : ∀ m, Locals i j mem m → m (.localSlot slot) = .pointer (.root (.localSlot 6)) none) :
    after (.localSlot d) = .pointer (.root (.localSlot 6)) (some rows.length) := by
  obtain ⟨m,t,args,ops,saved,send,got⟩ := installed.arguments tr pc free
  have arg := (send 0 slot move).trans (congrArg some (loc _ ops))
  have data := (saved.slot_eq (by decide)).trans held
  change (Loop.StdLib.sliceView t args).map Reply.value = _ at got
  rcases args with _ | ⟨p,_|⟨q,qs⟩⟩
  · contradiction
  · have ref := Option.some.inj arg
    change p = _ at ref
    rw [ref,Loop.StdLib.sliceView,Addr.load,data] at got
    exact (Option.some.inj got).symm
  have ref : p = _ := Option.some.inj arg
  rw [ref] at got
  contradiction

theorem resolved_slice (svc : Adapts lib ad) (step : Transition lib wired.id 10 mem after)
    (held : mem (.localSlot 6) = .vector rows) : GateSlice rows.length after 22 := by
  refine ⟨_,conversion_slice (fn := 34) (slot := 23) step svc.borrowed rfl rfl rfl held ?_⟩
  intro m ops
  apply ops.extract (lo := 11) (len := 2) held rfl
  exact fun _ _ => rfl

theorem converted_slice (svc : Adapts lib ad) (step : Transition lib v17.id 8 mem after)
    (held : mem (.localSlot 6) = .vector rows) : GateSlice rows.length after 18 := by
  refine ⟨_,conversion_slice (fn := 28) (slot := 19) step svc.forwarded rfl rfl rfl held ?_⟩
  intro m ops
  apply ops.extract (lo := 9) (len := 2) held rfl
  exact fun _ _ => rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
