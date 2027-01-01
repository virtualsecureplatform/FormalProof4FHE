module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBankSwitch

@[expose] public section
/-! Check the lifetime of the setup reference up to both calls of the switching key oracle. -/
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
open Parents (Nested ambient outer_push Foreign Existing walk_kept retain)
open Loop.Wiring.Prelude (Walk Other)
open HayateRustUllbcEffects (base)
variable {a₀ a₁ : Addr} {origin : Heap} {api : Surface} {ℓ : Nat} {num : Option Nat}
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)
open HayateRustUllbcStore (replace root_eq)
variable {src dst tmp off ty ty' : Nat} {place : Place}
open Loop.Wiring.Prelude (Radix GateSlice)
open Loop (indexAt countWith)
open Parents (Main rotation switching Front)
variable {solo : Bool} {packet : Datum} {radix : Radix} {other : Other}
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Parents (mainAddress switchAddress atCell Pass)
open NativeRootMessage (Digest)
variable {bank : Bool → List Digest} {ds : List Digest} {front : Bool}
open Parents (localPointer transfer Slicing)
variable {pre : Bool} {m₀ : Heap}
variable {pcs : List Nat} {id : Nat}
def keyPrefix (solo : Bool) :=
  if solo then
    [0,2,4,5,8,12,16,20,23,26,28,30,32,34,36,38,41,43,44,46,49,51,54,56,58,60,62,
     63,64,65,66,67,68,69,70,71,72,73,74,75,76,78,80,83,86,89,90,92,95,97,99,101,
     105,108,111,112,113,114,116,119,121]
  else
    [0,2,4,7,11,14,16,18,20,22,24,26,28,30,32,34,36,37,40,44,46,47,49,53,55,57,59,63,66]

def keyOracle (solo : Bool) := if solo then 121 else 66

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 85000 in
theorem key_prefix_guard (solo : Bool) :
    Parents.backwards (keySite solo).path.method (keyPrefix solo).contains = true ∧
    (keyPrefix solo).all (guarded [1,3] (if solo then singleLoans else batchLoans)
      (keySite solo).path.method) = true := by
  cases solo <;> decide +kernel

theorem Storage.key_prefix (safe : Storage lib) (start : HasTranscript origin)
    (seen : Before lib (keySite solo).path.method j origin mem) (site : j ∈ keyPrefix solo) :
    Shielded true [1,3] origin mem := by
  obtain ⟨id,initial⟩ := start
  obtain ⟨closed,checked⟩ := key_prefix_guard solo
  apply seen.induct (F := Shielded true [1,3] origin) closed
    (by cases solo <;> decide) (by simpa using site) (Shielded.refl _ _ _)
  intro n m m' live prior held tr
  have current := (held.slot List.mem_cons_self).trans initial
  have code := List.all_eq_true.mp checked n (by simpa using live)
  apply held.trans
  cases solo
  · exact safe.guarded_step rfl tr code (batch_loans safe prior.prior current (by decide))
  exact safe.guarded_step rfl tr code (single_loans safe prior.prior current)

theorem SwitchBank.saved (input : SwitchBank origin ds) (h : Shielded true [1,3] origin mem) :
    SwitchBank mem ds := by
  obtain ⟨a,ref,out,load⟩ := input
  refine ⟨a,(h.slot (by decide)).trans ref,out,?_⟩
  unfold Stored
  rw [h.load (ptr := bankField false a) out]
  exact load

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
