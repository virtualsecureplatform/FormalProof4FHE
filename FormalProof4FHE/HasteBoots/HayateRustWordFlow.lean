module
public import FormalProof4FHE.HasteBoots.HayateRustWordEval
public import FormalProof4FHE.HasteBoots.HayateRustTagSafety
public import FormalProof4FHE.HasteBoots.HayateRustSource.WordReads

@[expose] public section
/-!
# Backwards validation of scalar reads and storage initialization
-/
namespace FormalProof4FHE.HasteBoots.HayateRustWordFlow

open HayateRustSource HayateRustMir
open HayateRustWordSites (expression reads)
open HayateRustTagReads (prior before successors observe)
open HayateRustTagOrigins (Origin)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d : Nat} {bb : Block} {term : Terminator}
    {stmt : Statement} {xs : List Statement} {ds : List Nat}
def entry (i pc : Nat) : List Nat :=
  let chunk := ((liveWords i)[pc/16]?).getD []
  (chunk[pc%16]?).getD []

/-- The control test runs after the comparison write or the call. -/
def exit (i j : Nat) (term : Terminator) : List Nat :=
  let ds := (successors term).flatMap (entry i)
  match term with
  | .ret _ => if (methods i).checked then observe (tags i) 0 ds else ds
  | .bool d .. | .switchInt d .. => observe (tags i) d ds
  | .assertOk _ =>
    match HayateRustAssertSites.lookup i j with
    | some t => t.slot :: ds
    | none => ds
  | _ => ds

def calls : Terminator → List Instruction
  | .invoke d fn _ => fn.interpret d
  | .ret (some ref) => [.visit ref]
  | _ => []

def endReads (i j : Nat) (term : Terminator) :=
  prior (tags i) (calls term) (exit i j term)

def extra (i j k : Nat) : List Nat :=
  match expression i j k with
  | some e => reads e
  | none => []

def fresh (s : Statement) (ds : List Nat) : Bool :=
  match s with
  | .live d => !(ds.contains d)
  | _ => true

/-- Reject any use of the initial contents of a StorageLive slot.
    Compute expression inputs before killing the assignment destination. -/
def needed (i j : Nat) (term : Terminator) : Nat → List Statement → Option (List Nat)
  | _, [] => some (endReads i j term)
  | k, s :: ss => do
    let ds ← needed i j term (k+1) ss
    if fresh s ds then
      return extra i j k ++ before (tags i) s.interpret ds
    else none

def check (i : Nat) (bb : Block) :=
  match needed i bb.number bb.endOp 0 bb.statements with
  | some ds => ds.all (entry i (bb.number+1)).contains
  | none => false

def valid (i : Nat) :=
  (entry i 1).all (wordInputs i).contains && (methods i).blocks.all (check i)

set_option maxHeartbeats 340000000 in
set_option maxRecDepth 90000 in
theorem verified : (List.range count).all valid = true := by decide +kernel

theorem checked (top : i < count) : valid i = true :=
  List.all_eq_true.mp verified i (List.mem_range.mpr top)

theorem boundary (top : i < count) (mem : d ∈ entry i 1) : d ∈ wordInputs i :=
  List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checked top)).1 d mem)

theorem block (top : i < count) (mem : bb ∈ (methods i).blocks) :
    ∃ ds, needed i bb.number bb.endOp 0 bb.statements = some ds ∧
      ∀ d ∈ ds, d ∈ entry i (bb.number+1) := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checked top)).2 _ mem
  unfold check at h
  split at h
  · rename_i ds eq
    exact ⟨ds,eq,fun d hd => List.contains_iff_mem.mp (List.all_eq_true.mp h d hd)⟩
  · contradiction
end
end FormalProof4FHE.HasteBoots.HayateRustWordFlow
