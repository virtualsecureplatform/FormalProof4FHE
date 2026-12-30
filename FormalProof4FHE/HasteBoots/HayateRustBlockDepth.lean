module
public import FormalProof4FHE.HasteBoots.HayateRustSource.BlockDepth
public import FormalProof4FHE.HasteBoots.HayateRustTagReads

@[expose] public section
/-!
# Progress through blocks without monitored instructions
-/
namespace FormalProof4FHE.HasteBoots.HayateRustBlockDepth

open HayateRustSource HayateRustMir
open HayateRustSource.BlockDepth (depth)
open HayateRustTagReads (successors)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i next : Nat} {bb : Block}
def rank (i j : Nat) := min 18 (depth i j)

def score (i j k : Nat) := if k = 0 then rank i j else 19

def descending (i j pc : Nat) : Bool :=
  match pc with
  | 0 => true
  | next+1 => decide (rank i next < rank i j)

def valid (i : Nat) (bb : Block) : Bool :=
  if bb.instructions.isEmpty then
    decide (0 < depth i bb.number ∧ depth i bb.number ≤ 18) &&
      (successors bb.endOp).all (descending i bb.number)
  else depth i bb.number == 0

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 52000 in
theorem verified : (List.range count).all (fun i => (methods i).blocks.all (valid i)) = true := by
  decide +kernel

theorem checked (top : i < count) (hit : bb ∈ (methods i).blocks) : valid i bb = true :=
  List.all_eq_true.mp (List.all_eq_true.mp verified i (List.mem_range.mpr top)) bb hit

theorem empty (top : i < count) (hit : bb ∈ (methods i).blocks)
    (len : bb.instructions.length = 0) :
    0 < depth i bb.number ∧ depth i bb.number ≤ 18 ∧
      ∀ pc ∈ successors bb.endOp, descending i bb.number pc = true := by
  have h := checked top hit
  rw [valid,List.length_eq_zero_iff.mp len] at h
  simp only [List.isEmpty_nil,ite_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact ⟨h.1.1,h.1.2,h.2⟩
theorem decrease (top : i < count) (hit : bb ∈ (methods i).blocks)
    (edge : next+1 ∈ successors bb.endOp) :
    score i next 0 < score i bb.number bb.instructions.length := by
  by_cases h : bb.instructions.length = 0
  · have lt := (empty top hit h).2.2 (next+1) edge
    simp only [score,h,ite_true]
    exact of_decide_eq_true lt
  · simp only [score,h,ite_false,ite_true,rank]
    exact Nat.lt_succ_of_le (Nat.min_le_left _ _)

theorem bounded (i j k : Nat) : score i j k ≤ 19 := by
  unfold score rank
  split
  · exact Nat.le_succ_of_le (Nat.min_le_left _ _)
  · exact Nat.le_refl _
end
end FormalProof4FHE.HasteBoots.HayateRustBlockDepth
