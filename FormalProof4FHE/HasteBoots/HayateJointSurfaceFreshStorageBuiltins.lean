module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStorageMethods

@[expose] public section
/-! Identify the only mutable receiver slots of built-in iterator and preflight methods. -/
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
open Cells (Output)
open HayateFlow (Cursor)
open HayateRustTokens (Token)
open Wire (Bytes)
variable {u v₀ : Base T} {tag : Erasure.Note α} {state : T} {initial stop₀ : Cursor}
  {ts : List Token} {logs : List Bytes} {out : Output i j mem req}
open Parents (Issued)
open Loop.Wiring.Scratch (middle receiver writesOnly)
open HayateRustUllbcEffects (destination follow)
variable {decl : Nat} {table : Logged.Router α T}
theorem bounded_middle (ok : writesOnly i j mem req.values ans.changes) :
    permittedWrites i mem req ans = true := by
  apply List.all_eq_true.mpr
  intro c hit
  obtain ⟨d,slot,dest⟩ := ok c hit
  rw [allowedWrite,dest]
  unfold receiver at slot
  split at slot <;> cases slot <;> rfl

theorem switch_iterator (issued : Issued 20 94 mem req)
    (ok : StdLib.advance mem req.values = some ans) :
    permittedWrites 20 mem req ans = true := by
  have arg : req.values[0]? = some (Parents.localPointer 100) :=
    issued.first (n := 3) (k := 2) (d := 102) rfl rfl (fun _ => rfl)
  unfold StdLib.advance at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  cases ok
  unfold StdLib.next
  split
  · apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,rfl⟩
    rw [allowedWrite,destination,follow,arg]
    rfl
  rfl

theorem bounded_standard (active : scopedFrame i = true)
    (issued : Issued i j mem req) (site : StdLib.site i j = some decl)
    (ok : StdLib.apply decl mem req.values = some ans) :
    permittedWrites i mem req ans = true := by
  have types : decl = 156 ∨ decl = 86 ∨ decl = 157 ∨ i = 20 ∧ j = 94 ∧ decl = 158 := by
    simp [scopedFrame] at active
    rcases active with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold StdLib.site at site <;>
      split at site <;> try contradiction
    all_goals (cases site; simp)
  rcases types with rfl | rfl | rfl | ⟨rfl,rfl,rfl⟩
  · change StdLib.index _ _ = some ans at ok
    unfold StdLib.index at ok
    split at ok <;> try contradiction
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    rfl
  · change StdLib.length _ _ = some ans at ok
    unfold StdLib.length at ok
    split at ok <;> try contradiction
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    cases ok
    rfl
  · simp only [StdLib.apply] at ok
    split at ok <;> try contradiction
    cases ok
    rfl
  exact switch_iterator issued ok

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
