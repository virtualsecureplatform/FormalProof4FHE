module
public import FormalProof4FHE.TFHE.PBSTriplePair
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple


/-- An inactive query forces every one of the 394 suffix words into
the wraparound interval [-2^17, 2^17). -/
theorem inactive_range (c : Cipher) (h : ¬ active c) (i : Suffix) :
    (c (some (rear i))).toNat < 131072 ∨
      4294836224 ≤ (c (some (rear i))).toNat := by
  let x : ℤ := (c (some (rear i))).toNat
  have he : expandedWord x 2 7 = 0 := by
    have hz (r : Fin 7) : signedDigit 2 7 x r = 0 :=
      of_not_not fun hn => h ⟨i,r,hn⟩
    rw [← signedDigit_sum]
    simp [hz]
  obtain ⟨k,hk⟩ := decomposition x 2 7 18
  change x - expandedWord x 2 7 = roundingError x 18 + 4294967296 * k at hk
  rw [he] at hk
  norm_num [roundingError,halfStep] at hk
  unfold x at *
  omega

theorem repeated_range (c : Cipher) (h : ¬ active (Native.combine .nand c c)) (i : Suffix) :
    let x := (c (some (rear i))).toNat
    x ≤ 65536 ∨ (2147418112 < x ∧ x ≤ 2147549184) ∨ 4294901760 < x := by
  have ha := inactive_range _ h i
  have hm := combine_eq .nand c c (some (rear i))
  have hx := (c (some (rear i))).isLt
  have hy := (Native.combine .nand c c (some (rear i))).isLt
  norm_num [Int.ModEq,Gate.form] at hm
  dsimp only
  omega
end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
