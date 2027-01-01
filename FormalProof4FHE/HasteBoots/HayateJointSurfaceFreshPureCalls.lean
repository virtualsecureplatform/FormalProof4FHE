module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshProfileBytes

@[expose] public section
/-! Read the value of a pure foreign function at its actual argument heap. -/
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

abbrev PureFn := Heap → List Datum → Option Datum

def Provides (lib : Imports S) (i j : Nat) (f : PureFn) :=
  ∀ x mem req ans y, lib.foreign i j x mem req = some (ans,y) →
    f mem req.values = some ans.value

variable {f : PureFn} {keep : List Nat} {fn : Nat}
    {router : Logged.Router α T} {note : Erasure.Annotation α T}

theorem provides_method (ok : router.Handles obj setup w device)
    (route : ∀ x m q, router.select i j x m q =
      Loop.StdLib.method x ((f m q.values).map (fun d => ⟨d,[]⟩))) :
    Provides (instrument device note) i j f := by
  intro x m q r y hit
  unfold instrument at hit
  obtain ⟨⟨ans,target⟩,ret,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  obtain ⟨tag,resp⟩ := ok.response _ _ _ _ _ _ _ ret
  rw [route] at resp
  cases found : f m q.values with
  | none => rw [found,Option.map_none,Loop.StdLib.method] at resp; cases resp
  | some val =>
    rw [found,Option.map_some,Loop.StdLib.method] at resp
    exact congrArg (fun r : Reply => some r.value) (resp.unique Logged.Method.pure).1.symm

theorem Provides.read (installed : Provides lib i j f)
    (tr : Transition lib i j mem after) (pc : Loop.producer i j = some (slot,fn))
    (args : Wired i j mem xs keep) :
    ∃ m, Loop.Wiring.Kept keep mem m ∧ f m xs = some (after (.localSlot slot)) := by
  obtain ⟨p,_,_,pass,rfl,rfl,rfl⟩ := tr
  obtain ⟨r,event,_,sent,_,result⟩ := Loop.produced pc pass rfl
  obtain ⟨values,saved⟩ := args.live pass rfl event
  refine ⟨_,saved,?_⟩
  rw [←values,result]
  exact installed _ _ _ _ _ sent

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
