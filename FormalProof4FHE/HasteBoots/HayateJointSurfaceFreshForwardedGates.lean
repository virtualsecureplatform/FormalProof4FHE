module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshConversionSlices

@[expose] public section
/-! Track gate lengths through conversion, reborrowing and the three relocated v17 calls. -/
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

theorem wired_forward (safe : Foreign lib) (service : Adapts lib ad)
    (init : ProgramAt mem k) (nested : Nested lib wired.id 14 v17.id mem after) :
    GateSlice k after 3 := by
  obtain ⟨endMem,prior,sent⟩ := nested
  have walk := prior.wired_path
  rw [show Parents.wiringPath = 0 :: 2 :: ([4,6,7] ++ [10]) from rfl] at walk
  obtain ⟨_,head,tail⟩ := walk.uncons
  obtain ⟨_,step,rest⟩ := tail.uncons
  obtain ⟨_,control,final⟩ := rest.split
  obtain ⟨rs,store,len⟩ := conversion_rows (wired_input safe service init head step) control
  obtain ⟨p,ptr⟩ := resolved_slice service final.single store
  obtain ⟨m,t,ys,body,_,_,args⟩ := sent.unpack (keep := []) rfl
  have next := body.slice (lo := 0) (dst := 21) (a := 2907) (b := 958) (c := 533) (e := 2906)
    ptr rfl rfl
  rw [len] at next
  exact ⟨migrate push p,(args 2 21 rfl).trans (congrArg (value push) next)⟩

theorem nand_forward (service : Adapts lib ad)
    (init : GateSlice k mem 3) (nested : Nested lib v17.id 12 general.id mem after) :
    GateSlice k after 3 := by
  obtain ⟨endMem,prior,sent⟩ := nested
  have walk := prior.v17_path
  rw [show Parents.nandPath = 0 :: ([2,4,5] ++ [8]) from rfl] at walk
  obtain ⟨_,step,rest⟩ := walk.uncons
  obtain ⟨_,control,final⟩ := rest.split
  obtain ⟨rs,store,len⟩ := conversion_rows (nand_input service init step) control
  obtain ⟨p,ptr⟩ := converted_slice service final.single store
  obtain ⟨m,t,ys,body,_,_,args⟩ := sent.unpack (keep := []) rfl
  have next := body.slice (lo := 0) (dst := 17) (a := 2644) (b := 2641) (c := 533) (e := 2643)
    ptr rfl rfl
  rw [len] at next
  exact ⟨migrate push p,(args 2 17 rfl).trans (congrArg (value push) next)⟩

set_option maxHeartbeats 30000000 in
theorem general_forward (safe : Foreign lib)
    (init : GateSlice k mem 3) (nested : Nested lib general.id 51 prefixed.id mem after) :
    GateSlice k after 3 := by
  obtain ⟨endMem,prior,sent⟩ := nested
  have saved := Parents.walk_kept (keep := [2,3,4]) prior.general_path safe (by decide +kernel)
  obtain ⟨m,t,ys,body,_,_,args⟩ := sent.unpack (keep := []) rfl
  obtain ⟨p,ptr⟩ := init
  have next := body.slice (lo := 8) (dst := 55) (a := 13989) (b := 2641) (c := 533) (e := 13990)
    ((saved.slot_eq (by decide)).trans ptr) rfl rfl
  exact ⟨migrate push p,(args 2 55 rfl).trans (congrArg (value push) next)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
