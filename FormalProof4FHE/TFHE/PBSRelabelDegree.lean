module
public import FormalProof4FHE.TFHE.PBSRelabelRank
public import Mathlib.Data.Fin.Tuple.Sort
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Relabel
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable (s : Finset Op)
def score (j : ℕ) := (s.filter fun p => p.1 = j).card + (s.filter fun p => p.2 = j).card

theorem incidences (B : Finset ℕ) (f : Op → ℕ) :
    (∑ j ∈ B, (s.filter fun p => f p = j).card) ≤ s.card := by
  have h (j) : (s.filter fun p => f p = j).card = ∑ p ∈ s, if f p = j then 1 else 0 := by
    rw [Finset.sum_boole,Nat.cast_id]
  simp only [h]
  rw [Finset.sum_comm]
  refine le_trans (b := ∑ _p ∈ s, (1 : ℕ)) ?_ (by simp)
  exact Finset.sum_le_sum fun p _ => by rw [Finset.sum_ite_eq];split <;> simp

theorem total (B : Finset ℕ) : (∑ j ∈ B, score s j) ≤ 2*s.card := by
  rw [two_mul]
  simp only [score,Finset.sum_add_distrib]
  exact Nat.add_le_add (incidences s B Prod.fst) (incidences s B Prod.snd)

def order (n : ℕ) : Equiv.Perm (Fin (n+1)) :=
  (Tuple.sort fun i : Fin (n+1) => -(score s i.val : ℤ)).symm

theorem earlier {n a b : ℕ} (ha : a < n+1) (hb : b ≤ a) :
    score s (index (order s n).symm a) ≤ score s (index (order s n).symm b) := by
  have hx := Tuple.monotone_sort (fun i : Fin (n+1) => -(score s i.val : ℤ))
    (show (⟨b,hb.trans_lt ha⟩ : Fin (n+1)) ≤ ⟨a,ha⟩ from hb)
  simp only [index,dite_eq_left ha,dite_eq_left (hb.trans_lt ha),order,Equiv.symm_symm]
  simpa only [Function.comp_apply,neg_le_neg_iff,Int.ofNat_le] using hx
end Circuit.Relabel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
