module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRootMapError

@[expose] public section
/-! Follow batch result adaptation, branching and extraction without assuming diagnostic contents. -/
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

def BatchSite.mapped : BatchSite → Nat
  | .switching => 653
  | _ => 216

def BatchSite.flow : BatchSite → Nat
  | .switching => 652
  | _ => 215

def BatchSite.residual : BatchSite → Nat
  | .switching => 583
  | _ => 36

def BatchSite.stopped (site : BatchSite) (e : Datum) :=
  Datum.data site.flow (some 1) [.data site.residual (some 1) [e]]

variable {base m₁ m₂ m₃ m₄ m₅ m₆ : Heap}

theorem BatchSite.Stages.rejected
    (path : site.Stages lib base m₁ m₂ m₃ m₄ m₅ m₆)
    (bad : m₂ (.localSlot site.path.slot) = .data 217 (some 1) [.tuple []]) : False := by
  obtain ⟨err,present,mapped⟩ := map_error_step (fromTag := 217) (src := site.path.slot)
    (dst := site.path.slot - 1) (ty := site.mapped) path.adjust
    (by cases site <;> decide +kernel) (by rw [←overwrite bad]; cases site <;> rfl)
  have branch : m₄ (.localSlot (site.path.slot - 2)) = site.stopped err := by
    apply path.branch.observed
    intro x fuel depth
    rw [←overwrite mapped]
    cases err <;> try contradiction
    all_goals cases site <;> rfl
  have hold : m₅ (.localSlot (site.path.slot - 2)) = site.stopped err := by
    apply path.inspect.observed
    intro x fuel depth
    rw [←overwrite branch]
    cases site <;> rfl
  obtain ⟨p,_,_,valid,pc,rfl,_⟩ := path.extract
  have exec : (source site.path.method site.path.extract).bind
      (fun b => localSteps b.body p.mem) = some p.middle := by
    rw [←pc,valid.hit,Option.bind_some,valid.localRun]
  rw [←overwrite hold] at exec
  have no : (source site.path.method site.path.extract).bind
      (fun b => localSteps b.body (HayateRustUllbcStore.replace p.mem
        (.localSlot (site.path.slot - 2)) (site.stopped err))) = none := by
    cases site <;> rfl
  rw [no] at exec
  contradiction

theorem BatchSite.Stages.accepted
    (path : site.Stages lib base m₁ m₂ m₃ m₄ m₅ m₆)
    (good : m₂ (.localSlot site.path.slot) = .data 217 (some 0) [.vector refs]) :
    m₆ (.localSlot (site.path.slot - 3)) = .vector refs := by
  have mapped : m₃ (.localSlot (site.path.slot - 1)) =
      .data site.mapped (some 0) [.vector refs] := by
    apply path.adjust.observed
    intro x fuel depth
    rw [←overwrite good]
    cases site <;> rfl
  have branch : m₄ (.localSlot (site.path.slot - 2)) =
      .data site.flow (some 0) [.vector refs] := by
    apply path.branch.observed
    intro x fuel depth
    rw [←overwrite mapped]
    cases site <;> rfl
  have hold : m₅ (.localSlot (site.path.slot - 2)) =
      .data site.flow (some 0) [.vector refs] := by
    apply path.inspect.observed
    intro x fuel depth
    rw [←overwrite branch]
    cases site <;> rfl
  apply path.extract.observed
  intro x fuel depth
  rw [←overwrite hold]
  cases site <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
