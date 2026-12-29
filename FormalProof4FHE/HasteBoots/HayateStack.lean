module
public import FormalProof4FHE.HasteBoots.HayatePullback

@[expose] public section
/-!
# Gate coordinates inside the stacked GKR address

The gate bits occur after bit 20 for half-outer Role 0, after bit
10 for round-outer Role 0 and at the end of Role 2. The lemma works
for any split, including a non-power-of-two batch padded with zeros.
The order in the slice passed to scalar_query is the original low
prefix followed by the original high suffix.
-/
namespace FormalProof4FHE.HasteBoots.HayateStack

open HayateGoldSix (K)
open HayateCandidates (Row)
open HayateProductLayer (dot_read)
open HayatePullback (shifted)
open HayateOpening (weights)
open WhirSharedSumcheck (folds dot)
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

def stack (b e : ℕ) (a : ℕ → Row) : Row := fun j =>
  a ((j / 2^b) % 2^e) (2^b * (j / 2^b / 2^e) + j % 2^b)

theorem at_block (xs : List K) (a : Row) (i : ℕ) :
    folds xs a i =
      ∑ l ∈ range (2^xs.length), a (2^xs.length*i+l) * weights xs l := by
  have h := shifted xs a i 0
  rw [add_zero,← dot_read] at h
  exact h.symm

theorem low (xs : List K) (e : ℕ) (a : ℕ → Row) (i : ℕ) :
    folds xs (stack xs.length e a) i = folds xs (a (i % 2^e)) (i / 2^e) := by
  rw [at_block,at_block]
  apply sum_congr rfl
  intro l hl
  have h := mem_range.mp hl
  rw [stack,Nat.mul_add_div (by positivity),Nat.div_eq_of_lt h,add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt h]

theorem middle (xs ys : List K) (a : ℕ → Row) (i : ℕ) :
    folds ys (folds xs (stack xs.length ys.length a)) i =
      ∑ g ∈ range (2^ys.length), folds xs (a g) i * weights ys g := by
  rw [at_block]
  apply sum_congr rfl
  intro g hg
  have h := mem_range.mp hg
  rw [low,Nat.mul_add_div (by positivity),Nat.div_eq_of_lt h,add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt h]

theorem projection (xs ys zs : List K) (a : ℕ → Row) :
    folds (xs++ys++zs) (stack xs.length ys.length a) 0 =
      ∑ g ∈ range (2^ys.length), weights ys g * folds (xs++zs) (a g) 0 := by
  simp only [HayateCube.append]
  simp only [← dot_read,dot]
  simp only [middle,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem padded (xs ys zs : List K) (a : ℕ → Row) (g : ℕ) (size : g ≤ 2^ys.length)
    (zero : ∀ i, g ≤ i → i < 2^ys.length → a i = 0) :
    folds (xs++ys++zs) (stack xs.length ys.length a) 0 =
      ∑ i ∈ range g, weights ys i * folds (xs++zs) (a i) 0 := by
  rw [projection]
  apply Eq.symm
  apply sum_subset (range_mono size)
  intro i hi no
  rw [zero i (by simpa using no) (mem_range.mp hi),← dot_read]
  simp [dot]

structure Layout where
  split : ℕ
  gates : ℕ

namespace Layout

variable (p : Layout)

def point (x : List K) := x.take p.split ++ (x.drop p.split).drop p.gates
def index (x : List K) := (x.drop p.split).take p.gates

theorem split_eq (x : List K) :
    x.take p.split ++ p.index x ++ (x.drop p.split).drop p.gates = x := by
  rw [index,List.append_assoc,List.take_append_drop,List.take_append_drop]

theorem eval (x : List K) (fits : p.split + p.gates ≤ x.length) (a : ℕ → Row) :
    folds x (stack p.split p.gates a) 0 =
      ∑ g ∈ range (2^p.gates), weights (p.index x) g * folds (p.point x) (a g) 0 := by
  have h := projection (x.take p.split) (p.index x) ((x.drop p.split).drop p.gates) a
  have idx : (p.index x).length = p.gates := by
    rw [index,List.length_take,List.length_drop,min_eq_left (by omega)]
  rw [split_eq,List.length_take,min_eq_left (by omega),idx] at h
  exact h

theorem length (x : List K) (fits : p.split + p.gates ≤ x.length) :
    (p.point x).length = x.length-p.gates := by
  rw [point,List.length_append,List.length_take,List.length_drop,List.length_drop]
  omega

end Layout

def halfOuter (ell : ℕ) : Layout := ⟨20,ell⟩
def roundOuter (ell : ℕ) : Layout := ⟨10,ell⟩
def switching (ell : ℕ) : Layout := ⟨11,ell⟩

theorem profiles (ell : ℕ) :
    (halfOuter ell).split + ell ≤ 21+ell ∧
    (roundOuter ell).split + ell ≤ 21+ell ∧
    (switching ell).split + ell ≤ 11+ell := by
  simp [halfOuter,roundOuter,switching]

end
end FormalProof4FHE.HasteBoots.HayateStack
