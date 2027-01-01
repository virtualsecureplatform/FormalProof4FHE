module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitArgAsSlice

@[expose] public section
/-! Follow the protected owner through the optional virtual-linear request loop. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Sends Before)
open Loop.Wiring (Kept Outer)
open Loop.Wiring.Scratch (locals_kept prepared_kept)
variable {α S : Type} {i j k n d fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post after taken middle : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {lift : Bool}
    {keep : List Nat} {ptr : Addr} {raw : Datum} {cells : PortCells}
open HayateRustUllbcMirror (Mirror)
open HayateRustUllbcRelocate (map_eq)
variable {ys : List Datum} {req : Request}
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (observedSlot Transition)
open Parents (apart reborrow)

open HayateRustMir (events)
open HayateRustSimulation (events_append)
open HayateRustUllbcHeap (Root)
open Loop (outgoing outgoing_step)
open Erasure (State)
variable {T : Type} {l limit remaining : Nat} {D : Type} {mark : D} {pc : Option Nat}
    {ps₀ : List (Passage S)} {rule : Nat → Heap → Nat → Prop}
    {origin : Heap} {machine : Imports (State α T)} {point : Decode α (State α T)}
    {input : Input α (State α T)}
variable {start stop : State α T} {path : List (Passage (State α T))}
    {dst src : Nat}
variable {g : DigestLoop} {part part' : LoopPart}
variable {v₀ : LoopBound} {s₀ : Nat}
open Parents (mutableAt)
open Loop.Wiring.Scratch (plainStep resultMem)
open Loop.Wiring (Wired)
open Loop (quiet_frame producer)
open HayateRustUllbcEffects (Change effects)
open HayateRustUllbcStore (away replace root_eq)
variable {r : Nat} {cs : List Change} {w : Datum}

open Loop.Wiring.Prelude (Walk)
open Parents (readPart)
variable {ℓ tx size : Nat}
open HayateRustUllbcEffects (base)
variable {f : PureFn}
open Parents (Nested)
open HayateRustUllbc (BasicBlock Invocation)
open HayateRustVerifiers (role)
variable {inv : Invocation} {bb : BasicBlock} {it : DigestIter}
    {b : Bool} {v : Entry} {api : Surface} {a₀ a₁ : Addr}
variable {rows slots : List Datum} {cell cfg : Datum} {root : Root} {pcs : List Nat}

theorem RowStorage.prefix_live (safe : RowStorage lib) (start : RowLive i ℓ tx origin)
    (active : i ∈ rowFrames) (pc : j ∈ rowPrior i)
    (prior : Before lib i j origin mem) : RowLive i ℓ tx mem := by
  have checked := List.all_eq_true.mp row_regions i active
  simp only [rowValid,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨top,sub⟩,closed⟩,valid⟩ := checked
  apply start.kept
  refine row_last (lib := lib) (i := i) (j := j) (origin := origin)
    (F := RowKept (rowLocals i) ℓ origin) ?_
  apply row_history prior (by simp [inInterval,pc]) closed top (RowKept.refl _ _ _)
  intro j before after zone history kept tr
  obtain ⟨code,loans⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid _ zone)
  have held := start.kept kept
  apply kept.trans
  apply row_transition tr (by simp [rowLocals]) held.proof
    (safe.protects zone sub) safe.clean _ code
  rcases Bool.or_eq_true_iff.mp loans with loan | empty
  · exact held.borrowed safe history (fun _ => start.kept) active (List.contains_iff_mem.mp loan)
  exact no_row_loans empty

def requestChecks : List Nat :=
  [24,26,27,28,30,32,35,39,44,48,50,53,57,58,61,62,65,66,71,75,78,81,84]

set_option maxHeartbeats 22000000 in
theorem request_checks :
    tracedInterval 24 22 29 requestChecks = true ∧
    requestChecks.all (fun j => (rowPrior 24).contains j && plainBlock [6,8,27] 24 j) = true :=
  by decide +kernel

structure CanonicalStorage (lib : Imports S) : Prop where
  base : RowStorage lib
  slice : ReadOnlyAt lib 24 22 derefVec
  guard : ∀ j ∈ requestChecks, RowImport lib 24 j 6 [6,8,27]

theorem CanonicalStorage.prepared (storage : CanonicalStorage lib)
    (start : RowLive 24 ℓ tx origin) (prior : Before lib 24 29 origin mem)
    (valid : ∀ m, Before lib 24 22 origin m → RequestVector 8 m) :
    PreparedRequests mem := by
  refine interval_fact prior request_checks.1 (by decide) (by decide) ?_ ?_
  · intro m t seen step
    exact prepared_requests storage.slice step (valid m seen)
  intro j m t member earlier live tr
  have check := List.all_eq_true.mp request_checks.2 _ member
  simp only [plainBlock,Bool.and_eq_true,List.contains_iff_mem] at check
  have ref := storage.base.prefix_live start (by decide) check.1 earlier
  exact live.held (row_transition (slot := 6) tr (by decide) ref.proof
    (storage.guard _ member) storage.base.clean (no_row_loans check.2.2) check.2.1)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
