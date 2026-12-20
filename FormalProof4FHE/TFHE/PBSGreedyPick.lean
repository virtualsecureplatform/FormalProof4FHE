module
public import FormalProof4FHE.TFHE.PBSEighthStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Greedy
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
variable {n : ℕ} (cs : Fin n → Cipher) (j : Fin n)
set_option exponentiation.threshold 18000

variable (I : Finset (Fin n)) (m : ℕ)

def prior := I.toList.map cs

theorem size : (prior cs I).length = I.card := by simp [prior]

theorem entry {i : Fin n} (hi : i ∈ I) : cs i ∈ prior cs I :=
  List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩

def usable := Free ⟨prior cs I,cs j⟩

/-- A blocked request stays in the calculation. Only the list of
equations used for the next unit shift omits it. -/
def picked : ℕ → Finset (Fin n)
  | 0 => ∅
  | m+1 =>
    let J := picked m
    if h : m < n then
      if usable cs ⟨m,h⟩ J then insert ⟨m,h⟩ J else J
    else J

theorem succ (h : m < n) :
    picked cs (m+1) = if usable cs ⟨m,h⟩ (picked cs m)
      then insert ⟨m,h⟩ (picked cs m) else picked cs m := by
  rw [picked]
  simp only [dite_eq_left h]

theorem past : ∀ i ∈ picked cs m, i.val < m := by
  induction m with
  | zero => simp [picked]
  | succ m ih =>
    by_cases hm : m < n
    · rw [succ cs m hm]
      split
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact Nat.lt_succ_self _
        exact Nat.lt_succ_of_lt (ih i hi)
      exact fun i hi => Nat.lt_succ_of_lt (ih i hi)
    exact fun i _ => Nat.lt_succ_of_lt (i.isLt.trans_le (le_of_not_gt hm))

theorem len : (picked cs m).card ≤ m := by
  induction m with
  | zero => simp [picked]
  | succ m ih =>
    by_cases hm : m < n
    · rw [succ cs m hm]
      split
      · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih)
      exact Nat.le_succ_of_le ih
    exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin];omega)
end Circuit.Greedy
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
