module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStorageBuiltins

@[expose] public section
/-! Establish the protected storage invariant for the assembled router and its instrumented execution. -/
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
theorem bounded_scan
    (ok : (Parents.scans radix other table).Handles obj setup w device)
    (active : scopedFrame i = true) (issued : Issued i j mem req)
    (run : device.foreign i j u mem req = some (ans,v₀))
    (ordinary : ∀ tag, (table.select i j u mem req).Responds obj setup w u ans v₀ tag →
      permittedWrites i mem req ans = true) :
    permittedWrites i mem req ans = true := by
  by_cases mid : middle i j = true
  · exact bounded_middle (Middle.protects ok _ _ _ _ _ _ _ mid run)
  by_cases pre : early i j = true
  · have no := (Loop.Wiring.Prelude.realizes ok).safe _ _ _ _ _ _ _ pre run
    rw [permittedWrites,no]
    rfl
  obtain ⟨tag,resp⟩ := ok.response _ _ _ _ _ _ _ run
  cases hit : StdLib.site i j with
  | none =>
    simp only [Parents.scans,Middle.install,ite_eq_right mid,StdLib.install,hit,
      Loop.Wiring.Prelude.install,ite_eq_right pre] at resp
    exact ordinary _ resp
  | some decl =>
    simp only [Parents.scans,Middle.install,ite_eq_right mid,StdLib.install,hit] at resp
    cases call : req.func <;> rw [call] at resp <;> try cases resp
    rename_i f
    by_cases eq : f = decl
    · subst decl
      exact bounded_standard active issued hit
        ((Middle.installed _).realizes ok _ _ _ _ _ _ _ _ hit call run)
    simp [eq] at resp
    cases resp

theorem scoped_ordinary (active : scopedFrame i = true) :
    Parents.allocating i j = false ∧ Parents.sliceFn i j = none ∧ Parents.monitored i = false := by
  simp [scopedFrame] at active
  rcases active with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,rfl⟩

theorem storage_installed
    (ok : (assembled radix other (scheduledInputs ad r read checker (protectedInputs radix svc))).Handles
      obj setup w device) : Storage (instrument device note) := by
  refine ⟨ok.cleanup,?_⟩
  intro i j active x m q ans y issued run
  obtain ⟨⟨out,next⟩,executed,eq⟩ := Option.map_eq_some_iff.mp run
  cases eq
  apply bounded_scan ok active issued executed
  intro tag resp
  obtain ⟨box,slice,mon⟩ := scoped_ordinary (j := j) active
  simp only [Parents.withParents,box,slice,mon,Bool.false_eq_true,ite_false] at resp
  exact bounded_methods active _ _ _ _ _ _ _ resp

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
