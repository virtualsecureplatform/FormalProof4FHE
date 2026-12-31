module
public import FormalProof4FHE.HasteBoots.HayateJointIssued
public import FormalProof4FHE.HasteBoots.HayateBatchScript

@[expose] public section
/-! The candidate book is fixed by the recorded columns before
BatchFold. Every member is a physical matrix over the base field.
The polynomial representation below only transports these evaluations
to the existing sparse sumcheck theorem. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign WhirParameters
open HayateGoldSix (K)
open HayateSparse (Trace)
open HayateBundles (Tuple)
open HayateProfiles (Tape)
open HayateCandidates.Book (unionRisk union_count)
open HayateQuantumBatchFold
open HayateChecks (Log Safe draw)
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
set_option pp.maxSteps 2000
set_option exponentiation.threshold 1024

namespace Batch

variable {i : Fin 6} {n d : ℕ} {a : Setup}

theorem card_candidates {E I J : Type} [Field E] [Fintype I] [Fintype J] [Fintype E]
    {C : I → (J → E) →ₗ[E] E} {A L : ℕ}
    (h : lists univ (fun j => bundle (R := Fin n) C j) A L) (y : I → Scales n E) :
    (candidates C A y).card ≤ L :=
  h y _ fun _ hu => (mem_filter.mp hu).2

theorem candidates_bound (good : Good liveRoots a) (y : Word i n) :
    (candidatesAt liveRoots a i y).card ≤ (stage i).w := by
  have h := card_candidates (C := code (E := Ext) liveRoots a i)
    (Joint.short (i := i) good (Fin n)) (includeBase y)
  refine le_trans ?_ h
  refine card_le_card_of_injOn includeBase (fun _ hx => ascends hx) ?_
  intro x _ z _ eq
  exact funext fun j => funext fun k =>
    (algebraMap Goldilocks Ext).injective (congrFun (congrFun eq j) k)

theorem bound (good : Good liveRoots a) (initial : i = 0 ∨ i = 2) (y : Word i n) :
    (candidatesAt liveRoots a i y).card ≤ 8 := by
  refine (candidates_bound good y).trans ?_
  rcases initial with rfl|rfl <;> decide

theorem bit_weights (x : Fin d → K) (j : ℕ) (lt : j < 2^d) :
    HayateOpening.weights (List.ofFn x) j =
      ∏ k : Fin d, low (x k) (j.testBit k.val) := by
  induction d generalizing j with
  | zero =>
    have eq : j = 0 := by simpa using lt
    simp [HayateOpening.weights,eq]
  | succ d ih =>
    have cap : j/2 < 2^d := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      exact lt
    rw [List.ofFn_succ,HayateOpening.weights,ih _ _ cap,Fin.prod_univ_succ,mul_comm]
    simp only [Fin.val_zero,Nat.testBit_zero,Fin.val_succ,Nat.testBit_succ]
    rcases Nat.mod_two_eq_zero_or_one j with eq|eq <;> simp [eq,low]

def row (u : Matrix i n) (j : Fin n) (k : ℕ) : K :=
  if h : k < (stage i).K then includeBase u ⟨k,h⟩ j else 0

def tuple (u : Matrix i n) : Tuple n :=
  fun j => HayateCandidates.polynomial (stage i).K.log2 (row u j)

theorem coefficient (u : Matrix i n) (j : Fin n) (k : Input i) :
    HayateCandidates.row (stage i).K.log2 (tuple u j) k.val = includeBase u k j := by
  rw [tuple,HayateCandidates.recovered _ _ _ (k.isLt.trans_eq (all_samples i).1.symm),
    row,dite_eq_left k.isLt]

theorem eval (x : Point i) (u : Matrix i n) (j : Fin n) :
    WhirBooleanRows.weight (stage i).K.log2 (HayateOpening.weights (List.ofFn x)) (tuple u j) =
      dot (weights i x) (fun k => includeBase u k j) := by
  change WhirBooleanRows.dot _ (HayateCandidates.row _ (tuple u j)) _ = _
  rw [WhirBooleanRows.dot,(all_samples i).1,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [coefficient,bit_weights _ _ (k.isLt.trans_eq (all_samples i).1.symm),mul_comm]
  rfl

end Batch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
