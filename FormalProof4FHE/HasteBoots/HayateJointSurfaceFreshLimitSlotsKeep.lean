module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitSlotsFactors

@[expose] public section
/-! Protect the numerical slot count while the wrappers process the proof and the outer transcript. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustUllbcStore (replace away root_eq)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 44000
namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps Sends Nested Before)
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (Walk Transition)
variable {α S : Type} {i j k n d r size tx ℓ : Nat}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {origin mem post after taken middle : Heap} {xs rows slots : List Datum}
    {a₀ : Addr} {cell : Datum}
variable {src dst fn u v h t off : Nat}
open Parents (apart reborrow)
open HayateRustUllbcEffects (follow base)
open Parents (mutableAt)
variable {keep pcs : List Nat} {b : Bool} {back : Incoming} {F : Heap → Prop}
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
open Loop.Wiring.Prelude (Radix Other mainConfig keyConfig okValue decomp readReceiver)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring (Wired)
variable {packet : Datum} {api : Surface} {radix : Radix} {other : Other} {pay : Datum}
    {a : Call α} {x y : S} {ans : Reply}
variable {mode : PureFn} {addr : Addr} {p : Passage S} {fuel depth : Nat}
open Parents (localPointer readPart)
open Loop (quiet_frame)

def slotInterval : Bool → List Nat
  | true =>
    [34,36,38,40,42,43,46,49,53,56,58,59,61,62,63,65,67,69,71,73,75,77,80,81,85,86,90,91,
   96,98,101,102,105,106,109,114,119,124,127,130,132,133,137,142,146,150,154,160]
  | false =>
    [34,36,38,40,41,43,44,45,47,49,51,53,55,57,59,62,63,67,68,72,73,78,80,83,84,87,88,91,
   96,101,106,109,112,114,115,119,124,128,132,136,142]

def slotShield (b : Bool) := [rowSlot (stackFrame b),slotReg b]

set_option maxHeartbeats 42000000 in
theorem slot_interval (b : Bool) :
    tracedInterval (stackFrame b) 30 (stackPC b 110) (slotInterval b) = true ∧
    (slotInterval b).all (plainBlock (slotShield b) (stackFrame b)) = true ∧
    (rowPrior (stackFrame b)).all (plainBlock (rowLocals (stackFrame b)) (stackFrame b)) =
      true := by cases b <;> decide +kernel

theorem RowStorage.slot_owner (safe : RowStorage lib)
    (start : RowLive (stackFrame b) ℓ tx origin)
    (prior : Before lib (stackFrame b) 30 origin mem) :
    atRow (rowSlot (stackFrame b)) ℓ mem := by
  have live : RowLive (stackFrame b) ℓ tx mem := by
    refine row_last (lib := lib) (i := stackFrame b) (j := 30) (origin := origin)
      (F := RowLive (stackFrame b) ℓ tx) ?_
    apply row_history prior (dst := stackPC b 122) (by cases b <;> decide)
      (by cases b <;> decide +kernel) (by cases b <;> decide) start
    intro j m t zone _ before step
    obtain ⟨code,loans⟩ := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp (slot_interval b).2.2 j zone)
    exact before.kept (row_transition step (by simp [rowLocals]) before.proof
      (safe.protects zone (by cases b <;> decide)) safe.clean (no_row_loans loans) code)
  exact live.proof

structure SlotMethods (lib : Imports S) (radix : Radix) : Prop where
  digits : DigitMethods lib radix
  numVars : ∀ b, ImportAt lib (stackFrame b) 30 false (slotShield b)
  preserve : ∀ b j, j ∈ slotInterval b →
    RowImport lib (stackFrame b) j (rowSlot (stackFrame b)) (slotShield b)


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
