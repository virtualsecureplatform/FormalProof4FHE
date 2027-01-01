module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPureCalls

@[expose] public section
/-! Install the comparison on the six outer sites while retaining all other methods. -/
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

def pureChoice (f : PureFn) (i j : Nat) (mem : Heap) (req : Request) :
    Cells.Choice α T i j mem req :=
  if valid : Cells.deferred i j = false then
    match f mem req.values with
    | some d => .silent valid (.pure d)
    | none => .reject
  else .reject

theorem method_pure (ordinary : Cells.deferred i j = false) (x : Base T)
    (m : Heap) (q : Request) (f : PureFn) :
    (pureChoice (α := α) f i j m q).method x =
      Loop.StdLib.method x ((f m q.values).map (fun d => ⟨d,[]⟩)) := by
  rw [pureChoice,dite_eq_left ordinary]
  cases f m q.values <;> rfl

def profileCompare : PureFn := fun mem args =>
  (idDifferent mem args).map fun b => .bits b.toNat

def compareSite (i j : Nat) :=
  (i == 0 || i == 1 || i == 4) && (j == 19 || j == 23)

def withComparison (svc : Services α T) : Services α T :=
  { svc with select := fun i j x m q =>
      if compareSite i j then pureChoice profileCompare i j m q else svc.select i j x m q }

theorem profile_route (radix : Radix) (other : Other) (svc : Services α T)
    (loc : compareSite i j = true) (x : Base T) (m : Heap) (q : Request) :
    (assembled radix other (withComparison svc)).select i j x m q =
      Loop.StdLib.method x ((profileCompare m q.values).map (fun d => ⟨d,[]⟩)) := by
  have active : (assembled radix other (withComparison svc)).select i j x m q =
      Parents.localMethod (withComparison svc).parents i j x m q := by
    simp only [compareSite,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at loc
    rcases loc with ⟨(rfl | rfl) | rfl,rfl | rfl⟩ <;> rfl
  have mon : Parents.monitored i = true := by
    simp only [compareSite,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at loc
    rcases loc.1 with (rfl | rfl) | rfl <;> rfl
  have ordinary : Cells.deferred i j = false := by
    simp only [compareSite,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at loc
    rcases loc with ⟨(rfl | rfl) | rfl,rfl | rfl⟩ <;> rfl
  rw [active,(withComparison svc).same mon]
  simp only [Services.router,withComparison,ite_eq_left loc]
  exact method_pure ordinary _ _ _ _

def ComparesProfiles (lib : Imports S) :=
  ∀ i j, compareSite i j = true → Provides lib i j profileCompare

theorem comparison_installed
    (ok : (assembled radix other (withComparison svc)).Handles obj setup w device) :
    ComparesProfiles (instrument device note) :=
  fun _ _ loc => provides_method ok (profile_route radix other svc loc)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
