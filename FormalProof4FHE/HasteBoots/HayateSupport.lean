module
public import FormalProof4FHE.HasteBoots.HayateSide

@[expose] public section
/-!
# Exact truncation at the query budget

A superposition initially supported on the empty database has at
most one new occupied cell per hash query. A private operation cannot
change that support. Consequently truncation at the total budget
does not alter the states used in the comparison.
-/
namespace FormalProof4FHE.HasteBoots.HayateSupport

open NativeRootMessage (Digest)
open HayateWave (Wave)
open HayateLayer (Map)
open HayateChallenge (extension)
open HayateCommutation (Port)
open HayateSide (Space Memory Visible action turn move)
open Matrix Quantum Finset
open scoped Matrix.Norms.L2Operator Kronecker Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000

variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] {j t : ℕ}

def sparse (j : ℕ) (v : Wave (Space X B)) := ∀ i, j < i.2.size → v i = 0

omit [DecidableEq X] [Fintype B] [DecidableEq B] in
def piece (v : Wave (Space X B)) (b : B) : Wave (Port X) :=
  fun i => v ((i.1,b),i.2)

def call (A : Matrix (Port X) (Port X) ℂ) (v : Wave (Space X B)) :=
  action (A ⊗ₖ (1 : Matrix B B ℂ)) v

theorem slice (A : Matrix (Port X) (Port X) ℂ) (v : Wave (Space X B)) (b : B) :
    piece (call A v) b = A *ᵥ piece v b := by
  funext z
  simp [piece,call,action,turn,mulVec,dotProduct,Fintype.sum_prod_type,
    kroneckerMap_apply,Matrix.one_apply,mul_ite,ite_mul]

variable {v : Wave (Space X B)}

omit [DecidableEq B] in
theorem external (h : sparse j v) (A : Map (Visible X B)) : sparse j ((extension A).apply v) := by
  intro i hi
  have zero : A.apply 0 = 0 := by simpa using A.sub 0 0
  have eq : (fun x => v (x,i.2)) = 0 := funext fun x => h (x,i.2) hi
  exact congrFun ((congrArg A.apply eq).trans zero) i.1

omit [DecidableEq X] [Fintype B] [DecidableEq B] in
theorem sparse_piece (h : sparse j v) (b : B) (i : Port X) (hi : j < i.2.size) :
    piece v b i = 0 := h _ hi

theorem next (h : sparse j v) : sparse (j+1) (call (compressedOracle X Digest) v) := by
  rintro ⟨⟨z,b⟩,D⟩ hi
  change piece (call _ v) b (z,D) = 0
  rw [slice,mulVec,dotProduct]
  refine sum_eq_zero fun i _ => ?_
  by_cases hA : compressedOracle X Digest (z,D) i = 0
  · rw [hA,zero_mul]
  have le := size_le_of_compressedOracle_apply_ne_zero hA
  rw [sparse_piece h b i (Nat.lt_of_succ_lt_succ (lt_of_lt_of_le hi le)),mul_zero]

omit [Fintype B] [DecidableEq B] in
theorem project (h : sparse j v) (le : j ≤ t) (b : B) :
    sizeProjector X Digest t *ᵥ piece v b = piece v b := by
  funext i
  by_cases ht : i.2.size ≤ t
  · simp [sizeProjector,mulVec,dotProduct,Matrix.diagonal_apply,ite_mul,ht]
  simp [sizeProjector,mulVec,dotProduct,Matrix.diagonal_apply,ht,
    sparse_piece h b i (by omega)]

theorem exact (h : sparse j v) (le : j < t) :
    (move X B t).apply v = call (compressedOracle X Digest) v := by
  funext i
  let b := i.1.2
  change piece (call (truncatedOracle X Digest t) v) b (i.1.1,i.2) =
    piece (call _ v) b (i.1.1,i.2)
  rw [slice,truncatedOracle,← mulVec_mulVec,project h le.le,← mulVec_mulVec,
    ← slice,project (next h) le]

end
end FormalProof4FHE.HasteBoots.HayateSupport
