module
public import FormalProof4FHE.HasteBoots.HayateLifted
public import FormalProof4FHE.HasteBoots.HayateOpening

@[expose] public section
/-!
# Reconstructing only the final weight cube

The callback starts with the equality table at the BatchFold point
and its prefix factor. Each DEEP term uses every subsequent challenge.
Each later shift starts at its own variable offset. The invariant
allows any remaining suffix, including the empty suffix at the final
dot product.
-/
namespace FormalProof4FHE.HasteBoots.HayateCube

open HayateGoldSix (K)
open HayateCandidates (Row)
open HayateSumcheck HayateShift
open HayateOpening (weights prefixScale restrict final_cube)
open HayateQuantumFold (scalar)
open WhirBooleanRows (table)
open WhirSharedSumcheck (fold folds update suffix)
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

variable {n d t k : ℕ}

theorem restrict_eq (xs : List K) (w : Row) : folds xs w = restrict xs w := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih => exact ih (fold w x)

theorem append (xs ys : List K) (w : Row) :
    folds (xs ++ ys) w = folds ys (folds xs w) := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih => exact ih (fold w x)

theorem end_weights (c : Claim) (msg : Messages k) (raw : Bytes k) :
    (endClaim k c msg raw).weights = folds (List.ofFn (challenges raw)) c.weights := by
  induction k generalizing c with
  | zero => simp [endClaim,folds]
  | succ k ih =>
    rw [endClaim,ih,List.ofFn_succ]
    rfl

abbrev Cube := List K → ℕ → Row

def base (point : List K) : Cube := fun alphas _ i =>
  prefixScale point alphas * weights (point.drop alphas.length) i

def add (f : Cube) (off : ℕ) (z scale : K) : Cube := fun alphas d i =>
  f alphas d i + update (alphas.drop off) z scale d i

def group (f : Cube) (off : ℕ) (q : Points t) (g : K) : Cube := fun alphas d i =>
  f alphas d i + ∑ j, update (alphas.drop off) (q.point j) (g^(j.val+1)) d i

def Valid (f : Cube) (past : List K) (n : ℕ) (w : Row) :=
  ∀ (xs : List K) (d : ℕ), n = d + xs.length →
    ∀ i < 2^d, folds xs w i = f (past ++ xs) d i

theorem initial (point : List K) : Valid (base point) [] point.length (weights point) := by
  intro xs d h i _
  rw [restrict_eq,final_cube _ _ (by omega)]
  rfl

namespace Valid

variable {past : List K} {f : Cube} {w : Row} (ok : Valid f past n w)
include ok

theorem propagate (xs : List K) (size : n = d+xs.length) :
    Valid f (past ++ xs) d (folds xs w) := by
  intro ys m h i hi
  rw [← append,List.append_assoc]
  exact ok _ _ (by rw [List.length_append]; omega) i hi

theorem shift (z scale : K) :
    Valid (add f past.length z scale) past n (fun j => w j + scale * table z n j) := by
  intro xs m h i hi
  rw [h, suffix xs m w z scale i hi, ok xs m h i hi, add, List.drop_left]

theorem shifts (q : Points t) (g : K) :
    Valid (group f past.length q g) past n
      (fun j => w j + ∑ l, g^(l.val+1) * table (q.point l) n j) := by
  intro xs m h i hi
  rw [group,List.drop_left]
  suffices ∀ s : Finset (Fin (t+1)),
      folds xs (fun j => w j + ∑ l ∈ s, g^(l.val+1) * table (q.point l) n j) i =
      f (past ++ xs) m i + ∑ l ∈ s, update xs (q.point l) (g^(l.val+1)) m i from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using ok xs m h i hi
  | @insert l s hl ih =>
    simp only [sum_insert hl, add_comm (g^(l.val+1) * _), add_comm (update xs (q.point l) _ _ _),
      ← add_assoc]
    have hs := suffix xs m
      (fun j => w j + ∑ v ∈ s, g^(v.val+1) * table (q.point v) n j)
      (q.point l) (g^(l.val+1)) i hi
    rw [← h,ih] at hs
    exact hs

theorem atEnd (i : ℕ) (hi : i < 2^n) : w i = f past n i := by
  simpa only [folds,List.append_nil] using ok [] n rfl i hi

end Valid

theorem round {past : List K} {f : Cube} (c : Claim) (msg : Messages k) (raw : Bytes k)
    (ok : Valid f past (d+k) c.weights) :
    Valid f (past ++ List.ofFn (challenges raw)) d (endClaim k c msg raw).weights := by
  rw [end_weights]
  exact ok.propagate _ (by rw [List.length_ofFn])

theorem advance {past : List K} {f : Cube} (c : Claim) (q : Points t) (g : K)
    (ok : Valid f past d c.weights) :
    Valid (group f past.length q g) past d (q.shifted c d g).weights :=
  ok.shifts q g

theorem deep {r : ℕ} (b : HayateLifted.Data r) (point : List K)
    (hw : b.w = weights point) (v : Fin r → K) (g h : K) :
    Valid (add (add (base point) 0 (scalar b.z) g) 0 (scalar b.z') h) [] point.length
      (b.combined point.length v g h).weights := by
  have hv : Valid (base point) [] point.length b.w := hw.symm ▸ initial point
  exact (hv.shift (scalar b.z) g).shift (scalar b.z') h

theorem terminal {past : List K} {f : Cube} (c : Claim) (target : Row)
    (ok : Valid f past n c.weights) :
    c.correct n target ↔ WhirSharedSumcheck.dot (2^n) target (f past n) = c.sigma := by
  unfold Claim.correct WhirSharedSumcheck.dot
  rw [sum_congr (s₂ := range (2^n)) rfl
    (show ∀ i ∈ range (2^n), target i * c.weights i = target i * f past n i from
      fun i hi => by rw [ok.atEnd i (mem_range.mp hi)])]

end
end FormalProof4FHE.HasteBoots.HayateCube
