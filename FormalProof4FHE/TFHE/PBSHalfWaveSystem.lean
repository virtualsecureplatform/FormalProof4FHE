module
public import FormalProof4FHE.TFHE.PBSHalfWaveSum
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.HalfWave
open Triple.Dormant Transcript Harmonic
variable {n : ℕ}
open scoped Classical

def place (b : Fin 12) : Suffix := ⟨b.val,by change _ < 394;omega⟩
def extra : Suffix := ⟨12,by decide⟩

theorem two (k : Tuple 13) (i : Suffix) (a b : Fin 13) (hab : a ≠ b)
    (h : ∀ j, takes j i ↔ j = a ∨ j = b) : label k i = k a + k b := by
  have he (j) : (if takes j i then k j else 0) =
      (if j = a then k j else 0) + if j = b then k j else 0 := by
    simp only [h]
    by_cases ha : j = a
    · subst j; simp [hab]
    simp [ha]
  simp only [label,he,Finset.sum_add_distrib]
  simp

theorem base (k : Tuple 13) (b : Fin 12) :
    label k (place b) = k 0 + k b.succ := by
  apply two k (place b) 0 b.succ (Fin.succ_ne_zero b).symm
  exact (by decide +kernel : ∀ b j, takes j (place b) ↔ j = 0 ∨ j = b.succ) b

theorem last (k : Tuple 13) : label k extra = k 1 + k 2 := by
  apply two k extra 1 2 (by decide)
  exact (by decide +kernel : ∀ j, takes j extra ↔ j = 1 ∨ j = 2)

theorem other (k : Tuple 13) (i : Suffix) (h : 12 < i.val) : label k i = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have hn : ¬ takes j i := by
    unfold takes
    split <;> rw [decide_eq_true_eq] <;> omega
  exact ite_eq_right hn

theorem system (k : Tuple 13) :
    (∀ i, label k i = 0) ↔ (∀ b : Fin 12, k 0 + k b.succ = 0) ∧ k 1 + k 2 = 0 := by
  constructor
  · exact fun h => ⟨fun b => (base k b).symm.trans (h _),(last k).symm.trans (h _)⟩
  rintro ⟨hb,hl⟩ i
  rcases lt_trichotomy i.val 12 with h|h|h
  · exact (base k ⟨i.val,h⟩).trans (hb _)
  · rw [show i = extra from Fin.ext h,last,hl]
  exact other k i h
end Circuit.HalfWave
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
