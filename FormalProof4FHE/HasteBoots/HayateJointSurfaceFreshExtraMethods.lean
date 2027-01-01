module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCollectorPaths

@[expose] public section
/-! Pass pure read-only services through the existing parameter, layout and write checks. -/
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
open HayateRustVerifiers (role)
open Loop (overwrite)
open Loop.Wiring.Prelude (observedSlot)
variable {b : Bool} {last mid : Heap}
variable {site : BatchSite} {refs : List Datum} {output err : Datum}
variable {ad : StatementAdapters}
variable {caller : Logged.Router α T} {d fn : Nat} {pc₀ : Passage S} {ev : Receipt}
    {f : PureFn} {r : RosterMethods} {read : PortReader α}
open Loop Loop.Wiring Loop.Wiring.Prelude
variable {methods₀ : Nat → Nat → Option PureFn} {checker : PureFn}
theorem check_pure (f : PureFn) (i j : Nat) (mem : Heap) (req : Request) :
    checkChoice (α := α) (T := T) (pureChoice f i j mem req) = pureChoice f i j mem req := by
  unfold pureChoice
  split
  · cases f mem req.values <;> rfl
  rfl

def extraSite (ad : StatementAdapters) (r : RosterMethods) (checker : PureFn) (i j : Nat) :=
  freeMethod ad r i j && (sliceServices checker i j).isNone && !queryRows i j &&
    !buildsLayouts i j && !(i == 19 && j == 38) && (parameterMethod i j).isNone

theorem extra_reader
    (ok : (assembled radix other (scheduledInputs ad r read checker
      (protectedInputs radix (withMethods parameterMethod (withMethods methods₀ svc))))).Handles
        obj setup w device)
    (free : extraSite ad r checker i j = true) (sel : methods₀ i j = some f) :
    ReadOnlyAt (instrument device note) i j f := by
  simp only [extraSite,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none] at free
  obtain ⟨⟨⟨⟨⟨ordinary,unused⟩,rows⟩,builds⟩,digits⟩,params⟩ := free
  apply read_only_method ok
  intro x m q
  rw [scheduledInputs,ordinary_route ordinary unused]
  simp only [protectedInputs,withLayouts,rows,builds,withStorage,digits,withMethods,params,sel,
    Bool.false_eq_true,ite_false,check_pure,ite_self]
  exact method_pure (by
    unfold freeMethod at ordinary
    simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp ordinary).2) x m q f

theorem installed_loans
    (ok : (assembled radix other (scheduledInputs ad r read checker
      (protectedInputs radix (withMethods parameterMethod (withMethods vectorLoan svc))))).Handles
        obj setup w device) : VectorLoans (instrument device note) := by
  intro site pc listed
  apply extra_reader ok
  all_goals
    cases site <;>
      simp only [ScheduleSite.inputs,List.mem_cons,List.not_mem_nil,or_false] at listed <;>
      repeat' first | subst pc | rcases listed with (rfl | listed)
  all_goals rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
