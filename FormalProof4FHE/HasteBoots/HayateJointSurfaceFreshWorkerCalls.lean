module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWorkerLoan

@[expose] public section
/-! Verify the accumulator, monomial, known-input and extraction callback loans. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare resolve)
open HayateRustUllbcMove (takeAll)
open HayateRustUllbc (Invocation End BasicBlock)
open HayateRustUllbcEffects (base destination follow store_away Path Change effects)
open HayateRustUllbcWriteback (Updates)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustUllbcStore (replace root_eq)
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 44000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Before mutableAt)
open Loop.Wiring (Kept)
open Loop.Wiring.Prelude (Transition Walk)
open Loop.Wiring.Scratch (locals_kept args_kept allowed writable operation write_kept)
open Loop (overwrite)
variable {S : Type} {i j k l d n fuel depth idx : Nat} {lib : Imports S}
    {x y : S} {mem post after mid src dst current taken : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {bb : BasicBlock} {req : Request}
    {keep : List Nat} {code : End} {loans : List Path} {cs : List Change} {inv : Invocation}
    {loc : Root} {ptr : Addr} {r : Datum}
variable {pc : Option Nat} {event : Option Receipt} {written : Heap} {hold : List Nat}
open Parents (apart readPart)
open Loop (Incoming uniqueFrom)
variable {wkr : Nat} {val : Datum} {off len tag cell transcript : Nat}
    {tail : List Datum} {pcs : List Nat} {origin : Heap}
variable {srcPC target : Nat}
/-- Closure local in the role frame, before the loop and callback pushes. -/
def closureSlot (i : Nat) :=
  match i with
  | 50 => 368
  | 78 => 244
  | _ => 443

def workerCell (i : Nat) := 2 * (2 * closureSlot i) + 1

def closureTag (i : Nat) :=
  match i with
  | 50 => 211
  | 78 => 647
  | _ => 650

set_option maxHeartbeats 16000000 in
theorem Storage.accumulator_saves (safe : Storage lib)
    (prior : Before lib 50 33 origin mem) (step : Transition lib 50 33 mem after)
    (h : HoldsClosure 211 (workerCell 50) transcript tail mem) :
    Saved [1] (workerCell 50) mem after := by
  apply safe.worker_loan (srcPC := 27) (off := 15) (len := 3) (d := 50) (target := 10)
    (pcs := [28,29,30,31,32]) (by unfold worker;decide) prior step h (by decide +kernel) rfl
  intro m live
  rw [←overwrite live.receiver,←allocation_set live.fields]
  rfl

set_option maxHeartbeats 16000000 in
theorem Storage.monomial_saves (safe : Storage lib)
    (prior : Before lib 50 64 origin mem) (step : Transition lib 50 64 mem after)
    (h : HoldsClosure 211 (workerCell 50) transcript tail mem) :
    Saved [1] (workerCell 50) mem after := by
  apply safe.worker_loan (srcPC := 59) (off := 8) (len := 3) (d := 112) (target := 11)
    (pcs := [61,63]) (by unfold worker;decide) prior step h (by decide +kernel) rfl
  intro m live
  rw [←overwrite live.receiver,←allocation_set live.fields]
  rfl

set_option maxHeartbeats 16000000 in
theorem Storage.known_saves (safe : Storage lib)
    (prior : Before lib 78 2 origin mem) (step : Transition lib 78 2 mem after)
    (h : HoldsClosure 647 (workerCell 78) transcript tail mem) :
    Saved [1] (workerCell 78) mem after := by
  apply safe.worker_loan (srcPC := 0) (off := 9) (len := 2) (d := 6) (target := 59)
    (pcs := []) (by unfold worker;decide) prior step h (by decide +kernel) rfl
  intro m live
  rw [←overwrite live.receiver,←allocation_set live.fields]
  rfl

set_option maxHeartbeats 16000000 in
theorem Storage.extract_saves (safe : Storage lib)
    (prior : Before lib 79 2 origin mem) (step : Transition lib 79 2 mem after)
    (h : HoldsClosure 650 (workerCell 79) transcript tail mem) :
    Saved [1] (workerCell 79) mem after := by
  apply safe.worker_loan (srcPC := 0) (off := 37) (len := 2) (d := 13) (target := 25)
    (pcs := []) (by unfold worker;decide) prior step h (by decide +kernel) rfl
  intro m live
  rw [←overwrite live.receiver,←allocation_set live.fields]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
