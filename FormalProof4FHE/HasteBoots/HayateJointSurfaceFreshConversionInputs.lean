module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshResultSteps

@[expose] public section
/-! Identify the submitted gate vector and NAND slice in the actual helper requests. -/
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

def ProgramAt (mem : Heap) (k : Nat) :=
  ∃ p rows, mem (.localSlot 3) = .pointer p none ∧ Loop.Wiring.Outer p ∧
    (gateVector p).load mem = some (.vector rows) ∧ rows.length = k

def ConvertedAt (wiredInput : Bool) (mem : Heap) (k : Nat) :=
  ∃ r : Conversion, mem (.localSlot 8) = r.result (resultDecl wiredInput) ∧
    ∀ rs, r = .ok rs → rs.length = k

theorem wired_input (safe : Foreign lib) (service : Adapts lib ad)
    (entry : ProgramAt mem k) (first : Transition lib wired.id 0 mem mid)
    (step : Transition lib wired.id 2 mid after) : ConvertedAt true after k := by
  obtain ⟨p,gs,prog,outside,load,rfl⟩ := entry
  obtain ⟨m,body,saved⟩ := Parents.transfer (keep := [9]) first safe rfl
  have ref : m (.localSlot 9) = .pointer p none := by
    apply body.extract (lo := 11) (len := 1) prog rfl
    intro h eq
    rw [←overwrite eq]
    rfl
  have held := Parents.retain (keep := []) first safe rfl
  obtain ⟨m',t,args,ops,left,values,response⟩ :=
    service.resolve.arguments (d := 8) (fn := 31) (keep := []) step rfl rfl
  have arg := (values 0 9 rfl).trans (congrArg some
    (((ops.kept (keep := [9]) rfl).slot_eq (by decide)).trans
      ((saved.slot_eq (by decide)).trans ref)))
  have data := ((held.trans left).load (a₀ := gateVector p) outside).trans load
  obtain ⟨r,run,result⟩ := Option.map_eq_some_iff.mp response
  refine ⟨r,result.symm,?_⟩
  rintro rs rfl
  have size := ad.wireRows _ _ _ run
  simp only [wireWidth,arg,Option.bind_eq_bind,Option.bind_some,data] at size
  exact (Option.some.inj size).symm

theorem nand_input (service : Adapts lib ad)
    (gates : GateSlice k mem 3) (step : Transition lib v17.id 0 mem after) :
    ConvertedAt false after k := by
  obtain ⟨p,ptr⟩ := gates
  obtain ⟨m,t,args,body,_,values,response⟩ :=
    service.convert.arguments (d := 8) (fn := 25) (keep := []) step rfl rfl
  have input := body.slice (lo := 13) (dst := 10) (a := 981) (b := 958) (c := 533) (e := 2635)
    ptr rfl rfl
  have arg := (values 1 10 rfl).trans (congrArg some input)
  obtain ⟨r,run,result⟩ := Option.map_eq_some_iff.mp response
  refine ⟨r,result.symm,?_⟩
  rintro rs rfl
  have size := ad.nandRows _ _ _ run
  simp only [nandWidth,arg,Option.bind_eq_bind,Option.bind_some] at size
  exact (Option.some.inj size).symm

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
