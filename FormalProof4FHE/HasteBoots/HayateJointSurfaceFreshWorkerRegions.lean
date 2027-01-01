module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshSaved

@[expose] public section
/-! Classify all callback blocks and verify the paths to the four private transcript calls. -/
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
def worker (i : Nat) := i = 50 ∨ i = 78 ∨ i = 79

def usesTranscript (i j : Nat) :=
  match i with
  | 50 => j == 33 || j == 64
  | 78 | 79 => j == 2
  | _ => false

def finalWorkerBlock (i j : Nat) :=
  (source i j).any fun b =>
    b.body.all (operation []) && match b.exit with
      | .ret | .abort _ => true
      | _ => false

def workerCovered (i : Nat) :=
  (methods i).blocks.all fun b => usesTranscript i b.number ||
    plainBlock [1] i b.number || finalWorkerBlock i b.number

set_option maxHeartbeats 24000000 in
theorem worker_covered (h : worker i) :
    workerCovered i = true ∧ reservedIn i [1] = true ∧ inKey i = false := by
  rcases h with rfl | rfl | rfl <;> decide +kernel

def workerPrior (i : Nat) : Incoming :=
  if i = 50 then fun
    | 28 => some 27
    | 29 => some 28
    | 30 => some 29
    | 31 => some 30
    | 32 => some 31
    | 33 => some 32
    | 61 => some 59
    | 63 => some 61
    | 64 => some 63
    | _ => none
  else fun
    | 2 => some 0
    | _ => none

theorem worker_prior (h : worker i) : uniqueFrom i (workerPrior i) = true ∧ i < count := by
  rcases h with rfl | rfl | rfl <;> decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
