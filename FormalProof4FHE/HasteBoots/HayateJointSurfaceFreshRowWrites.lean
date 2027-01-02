module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowGuard

@[expose] public section
/-! Check simultaneous writeback against the address captured when arguments were taken. -/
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

open HayateRustUllbcHeap (Root)
open HayateRustUllbcEffects (Change base destination follow store_away Path)
open HayateRustUllbcWriteback (Updates)
open HayateRustUllbc (Invocation End BasicBlock Place)
open HayateRustUllbcExit (leave drop)
open Loop.Wiring.Scratch (direct allowed writable operation write_kept take_kept unchanged)
open Parents (AtExit Issued Prepared mutableAt Nested)
open Loop.Wiring.Prelude (Walk)
open HayateRustVerifiers (role)
variable {cs : List Change} {c : Change} {loans : List Path} {loc : Root}
    {inv : Invocation} {exit : End} {bb : BasicBlock} {event : Option Receipt}
    {pc : Option Nat} {ℓ src dst off len idx tag slot fn tmp : Nat} {origin : Heap}
    {pcs more : List Nat} {back : Incoming} {api : Surface} {b : Bool} {v : Entry}
/-- A watch may follow a shared slice inside an aggregate, as well as a
    pointer in a single argument slot. -/
def cellWrite (keep : List Nat) (watch : Heap → Option Root) (mem : Heap)
    (xs : List Datum) (c : Change) :=
  staysOff keep (watch mem) (destination mem xs c)

def CellImport (lib : Imports S) (i j : Nat) (watch : Heap → Option Root) (keep : List Nat) :=
  ∀ x m req ans y, Issued i j m req → lib.foreign i j x m req = some (ans,y) →
    ans.changes.all (cellWrite keep watch m req.values) = true

def pointerWatch (d : Nat) (m : Heap) := (m (.localSlot d)).target.bind base

def StableWatch (keep : List Nat) (watch : Heap → Option Root) :=
  ∀ {m t}, Loop.Wiring.Kept keep m t → watch t = watch m

theorem pointer_stable (live : d ∈ keep) : StableWatch keep (pointerWatch d) := by
  intro m t kept
  rw [pointerWatch,pointerWatch,kept.slot_eq live]

variable {watch : Heap → Option Root}

theorem cell_effect (ok : HayateRustUllbcEffects.apply mem xs middle c = some after)
    (ref : watch mem = some (.allocation ℓ))
    (check : cellWrite keep watch mem xs c = true) : RowKept keep ℓ middle after := by
  obtain ⟨ptr,dest,store⟩ := changed ok
  intro r hold
  apply store_away store
  left
  intro found
  simp [cellWrite,staysOff,dest,ref,found,hold] at check

theorem row_effect (ok : HayateRustUllbcEffects.apply mem xs middle c = some after)
    (ref : atRow d ℓ mem)
    (check : rowWrite keep d mem xs c = true) : RowKept keep ℓ middle after :=
  cell_effect (watch := pointerWatch d) ok ref check

theorem cell_effects (ok : cs.foldlM (HayateRustUllbcEffects.apply mem xs) middle = some after)
    (ref : watch mem = some (.allocation ℓ)) (check : cs.all (cellWrite keep watch mem xs) = true) :
    RowKept keep ℓ middle after := by
  induction cs generalizing middle with
  | nil => cases ok; exact RowKept.refl _ _ _
  | cons c cs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp check
    exact (cell_effect first ref head).trans (ih rest tail)

theorem row_effects (ok : cs.foldlM (HayateRustUllbcEffects.apply mem xs) middle = some after)
    (ref : atRow d ℓ mem) (check : cs.all (rowWrite keep d mem xs) = true) :
    RowKept keep ℓ middle after :=
  cell_effects (watch := pointerWatch d) ok ref check

def rowLoan (keep : List Nat) (ℓ : Nat) (mem : Heap) (xs : List Datum) (p : Path) :=
  staysOff keep (some (.allocation ℓ)) ((follow mem xs p).bind Datum.target) = true

theorem cell_loans (changes : Updates mem xs post loans cs)
    (ref : watch mem = some (.allocation ℓ)) (ok : ∀ p ∈ loans, rowLoan keep ℓ mem xs p) :
    cs.all (cellWrite keep watch mem xs) = true := by
  induction changes with
  | nil => rfl
  | @cons path c ps cs head _ ih =>
    obtain ⟨a,v,target,_,rfl⟩ := head
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,ih (fun p h => ok p (List.mem_cons_of_mem _ h))⟩
    rw [cellWrite,ref]
    exact ok path List.mem_cons_self

theorem row_loans (changes : Updates mem xs post loans cs)
    (ref : atRow d ℓ mem) (ok : ∀ p ∈ loans, rowLoan keep ℓ mem xs p) :
    cs.all (rowWrite keep d mem xs) = true :=
  cell_loans (watch := pointerWatch d) changes ref ok

def RowImport (lib : Imports S) (i j d : Nat) (keep : List Nat) :=
  ∀ x m req ans y, Issued i j m req → lib.foreign i j x m req = some (ans,y) →
    ans.changes.all (rowWrite keep d m req.values) = true

def RowLoans (i j ℓ : Nat) (keep : List Nat) (mem : Heap) :=
  ∀ loans, mutableAt i j = some loans → ∀ mid m xs, Prepared i j mem mid m xs →
    ∀ loan ∈ loans, rowLoan keep ℓ m xs loan

theorem no_row_loans (ok : (mutableAt i j).all (fun ps => ps.isEmpty) = true) :
    RowLoans i j ℓ keep mem := by
  intro loans hit mid m xs issued loan active
  rw [hit,Option.all_some] at ok
  rw [List.isEmpty_iff.mp ok] at active
  contradiction

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
