module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshShieldExit

@[expose] public section
/-! Bound the write footprint of imported methods in the direct and switching frames. -/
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
variable {m₁ m₂ m₃ m₄ m₅ m₆ : Heap} {err : Datum} {f : PureFn}
variable {bs : BorrowSite} {s : ScheduleSite} {fn : Nat} {rows : List Datum}
open Loop.Wiring.Prelude (ReadOnly clear)
variable {q : Passage S} {m₇ : Heap}
variable {e : Receipt} {z : Heap} {rs : ScheduleRefs}
open HayateRustVerifiers (role)
variable {b : Bool} {v : Entry} {r : Passage S}
variable {idx : Nat} {w : Heap}
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)
open Loop.Wiring.Prelude (keyConfig switchingConfig)
variable {src dst ty off : Nat} {place : Place}
variable {solo : Bool}
open HayateRustUllbcHeap (Root)
open HayateRustUllbcEffects (Change)
open HayateRustUllbcEffects (base destination follow store_away Path)
open HayateRustUllbcWriteback (Updates)
variable {key : Bool} {cs : List Change} {c : Change} {loans : List Path}
    {loc : Root} {more : List Nat}
open HayateRustUllbc (Invocation End BasicBlock)
open HayateRustUllbcExit (leave drop)
open Loop.Wiring.Scratch (direct allowed writable operation write_kept take_kept unchanged)
open Parents (AtExit Issued Prepared mutableAt)
variable {inv : Invocation} {exit : End} {bb : BasicBlock} {event : Option Receipt}
variable {pc : Option Nat}
open Loop.Wiring.Prelude (Walk)
open Loop (indexAt countWith)
open Parents (segment localPointer)
variable {pcs : List Nat} {back : Incoming} {origin : Heap}
def scopedFrame (i : Nat) := [5,9,19,20,42,60,44,64,65,50,78,79].contains i

def inKey (i : Nat) := i == 19 || i == 20

/-- Preserve parameters, setup, gate inputs, configuration, proof, lengths,
digits, normalized switch inputs, widths, fold weights, shared proof references,
returned queries, extraction dimensions, terminal subclaims and claim lists.
Method 9 keeps the direct relation input, normalized shape and returned subclaim.
Method 79 also retains its gate index, extraction slice and borrowed arguments.
The parameter loans in slots 430 and 35 cross a call before the switch handoff.
Direct digit and helper borrows stay live until the lookup wrappers.
Lookup replies remain live until the deferred stage builders take them. -/
def reserved : Nat → List Nat
  | 5 => [1,2,3,4,38,39,49,82,85,134,162,165,186,187,195,199,204,206,207,211,224,271,299,411,393,428,430,432]
  | 9 => [1,2,4,24,105]
  | 19 => [1,2,3,7,8,9,10,11,12,34,35,36,37,41,45,54,118,160,184,188,207,215,219,223,225,234,239,295]
  | 20 => [1,2,3,4,5,6,7,8,46,47,55,63,65,67,76,88,89,90,91,236,276,281,383,387,411,469]
  | 42 | 60 => [2]
  | 44 | 64 | 65 => [1,2,3,4,7]
  | 50 => [1,50,112]
  | 78 => [1,6]
  | 79 => [1,3,5,6,7,8,9,13]
  | _ => []

structure Storage (lib : Imports S) : Prop where
  clean : lib.cleanup = Parents.discard
  scope : ∀ i j, scopedFrame i = true → ImportAt lib i j (inKey i) (reserved i)

def reservedIn (i : Nat) (keep : List Nat) :=
  scopedFrame i && keep.all (reserved i).contains

theorem Storage.protects (safe : Storage lib) (ok : reservedIn i keep = true) :
    ImportAt lib i j (inKey i) keep := by
  intro x m req ans y issue call
  obtain ⟨active,sub⟩ := Bool.and_eq_true_iff.mp ok
  have all := safe.scope i j active _ _ _ _ _ issue call
  apply List.all_eq_true.mpr
  intro c hit
  have legal := List.all_eq_true.mp all c hit
  unfold allowedWrite offShield at legal ⊢
  cases baseAt : (destination m req.values c).bind base with
  | none => rw [baseAt] at legal; contradiction
  | some r =>
    rw [baseAt] at legal
    cases r with
    | localSlot d =>
      simp only [Option.any_some,shield,Bool.not_eq_true'] at legal ⊢
      by_contra bad
      have held := List.all_eq_true.mp sub d (by simpa using bad)
      rw [held] at legal
      contradiction
    | _ => exact legal

def plainBlock (keep : List Nat) (i j : Nat) :=
  shieldBlock keep i j && (mutableAt i j).all (fun ps => ps.isEmpty)

theorem Storage.step (safe : Storage lib) (ok : reservedIn i keep = true)
    (tr : Transition lib i j mem after) (code : plainBlock keep i j = true) :
    Shielded (inKey i) keep mem after := by
  obtain ⟨static,empty⟩ := Bool.and_eq_true_iff.mp code
  exact shield_transition tr (safe.protects ok) safe.clean (no_loans empty) static

theorem Storage.walk (safe : Storage lib) (ok : reservedIn i keep = true)
    (walk : Walk lib i pcs mem after) (code : pcs.all (plainBlock keep i) = true) :
    Shielded (inKey i) keep mem after := by
  induction walk with
  | nil => exact Shielded.refl _ _ _
  | cons first _ ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp code
    exact (safe.step ok first head).trans (ih tail)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
