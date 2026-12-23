module
public import FormalProof4FHE.TFHE.PBSDirectRenew
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section
variable (i : Suffix) (r : Fin stock.ksRows) (j : Fin (halfStep stock.ksBits))

def singleRow (w : Z) : Direction :=
  fun l k m => if l = i ∧ k = r ∧ m = j then w else 0

def digit (c : Cipher) := ksDigit stock (c (some (rear i))).toNat r

theorem single_eq (c : Cipher) (w : Z) :
    coeff c (singleRow i r j w) =
    -(digitSign (digit i r c) : Z) * (if slot (digit i r c) = j.val then w else 0) := by
  unfold coeff
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single r]
    · simp only [singleRow, digit, true_and, neg_mul]
      split
      · simp only [Fin.ext_iff]; rfl
      · rename_i h
        have hn : slot (digit i r c) ≠ j.val := fun he => h (he.symm ▸ j.isLt)
        simp only [digit] at hn
        simp only [hn, ↓reduceIte]
    · intro k _ hk
      simp [singleRow,hk]
    · simp
  · intro l _ hl
    simp [singleRow,hl]
  · simp

/-- One previously unused nonzero signed digit suffices. Its table entry
already belongs to the original evaluation key. -/
theorem unused (q : Record)
    (h : digit i r q.current ≠ 0) (hj : slot (digit i r q.current) = j.val)
    (hp : ∀ c ∈ q.prior, digit i r c = 0 ∨ slot (digit i r c) ≠ j.val) : Free q := by
  refine ⟨singleRow i r j (-(digitSign (digit i r q.current) : Z)),?_,?_⟩
  · intro c hc
    rw [single_eq]
    rcases hp c hc with hz|hz
    · simp [hz,digitSign]
    · simp [hz]
  · rw [single_eq,ite_eq_left hj]
    by_cases hn : digit i r q.current < 0 <;> simp [digitSign,hn,h]
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
