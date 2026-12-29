module
public import FormalProof4FHE.HasteBoots.HayateOpening
public import FormalProof4FHE.HasteBoots.HayateShift

@[expose] public section
/-!
# Weight updates at the Rust WHIR terminal comparison

A shift is recorded before the next group of sumcheck rounds. Each of
its points therefore consumes exactly the challenges after its offset.
Keep this property for every continuation, including repeated points.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustWeights
open HayateGoldSix (K)
open HayateSumcheck (Claim Bytes Messages challenges endClaim)
open WhirSharedSumcheck (dot fold folds update suffix)
open HayateCandidates (Row)
open WhirBooleanRows (table)
open HayateShift (Points)
open scoped Classical
noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

variable {k d n : Nat}

theorem append (xs ys : List K) (w : Row) :
    folds (xs ++ ys) w = folds ys (folds xs w) := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem restrict (xs : List K) (w : Row) :
    HayateOpening.restrict xs w = folds xs w := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem previous (c : Claim) (msg : Messages k) (raw : Bytes k) :
    (endClaim k c msg raw).weights = folds (List.ofFn (challenges raw)) c.weights := by
  induction k generalizing c with
  | zero => rw [endClaim,List.ofFn_zero,folds]
  | succ k ih =>
    rw [endClaim,ih,List.ofFn_succ (f := challenges raw),folds]
    rfl

def term (d : Nat) (poly : Row) (xs : List K) (z scale : K) :=
  dot (2^d) poly (update xs z scale d)

theorem add_term (d : Nat) (poly w : Row) (xs : List K) (z scale : K) :
    dot (2^d) poly (folds xs (fun i => w i + scale * table z (d + xs.length) i)) =
      dot (2^d) poly (folds xs w) + term d poly xs z scale := by
  unfold term dot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [suffix _ _ _ _ _ _ (Finset.mem_range.mp hi),mul_add]

theorem aggregate {I : Type} (d : Nat) (poly w : Row) (xs : List K)
    (z scale : I → K) (s : Finset I) :
    dot (2^d) poly
      (folds xs (fun j => w j + ∑ i ∈ s, scale i * table (z i) (d + xs.length) j)) =
        dot (2^d) poly (folds xs w) + ∑ i ∈ s, term d poly xs (z i) (scale i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s fresh ih =>
    simp only [Finset.sum_insert fresh]
    simp only [add_comm (scale i * _),add_comm (term _ _ _ (z i) _),← add_assoc]
    rw [add_term,ih]

theorem shifted (d : Nat) (poly : Row) (c : Claim) (xs : List K) (q : Points n) (g : K) :
    dot (2^d) poly (folds xs (q.shifted c (d + xs.length) g).weights) =
      dot (2^d) poly (folds xs c.weights) +
        ∑ i : Fin (n+1), term d poly xs (q.point i) (g^(i.val+1)) :=
  aggregate d poly c.weights xs q.point (fun i => g^(i.val+1)) Finset.univ
end
end FormalProof4FHE.HasteBoots.HayateRustWeights
