module
public import FormalProof4FHE.TFHE.PBSRouteCycle
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cross
open Double Triple.Dormant Fiber Slide

/-- Parity of a signed, base-four switching digit. -/
def bit (r : Fin 7) (x : ℤ) : ZMod 2 := (signedDigit 2 7 x r : ZMod 2)
def stride (r : Fin 7) : ℤ := 131072 * 4^r.val

theorem bit_val (r : Fin 7) (x : ℤ) :
    ((bit r x).val : ℤ) = signedDigit 2 7 x r % 2 := by
  rw [bit,ZMod.val_intCast]
  norm_num

theorem digit_congr (r : Fin 7) {x y : ℤ} (h : x ≡ y [ZMOD 2^32]) :
    bit r x = bit r y := by
  unfold bit signedDigit
  simp only [show (32:ℕ) - 7 * 2 = 18 by decide]
  rw [show (x + 2^18 * Tail.offset 2 7 + halfStep 18) % 2^32 =
      (y + 2^18 * Tail.offset 2 7 + halfStep 18) % 2^32 from (h.add_right _).add_right _]

theorem toggle (r : Fin 7) (x : ℤ) : bit r (x - 2*stride r) ≠ bit r x := by
  intro h
  have hh := (bit_val r (x - 2*stride r)).symm.trans ((congrArg (fun z : ZMod 2 => (z.val:ℤ)) h).trans
    (bit_val r x))
  fin_cases r <;> norm_num [signedDigit,Tail.digit,stride] at hh <;> omega

theorem flip (r : Fin 7) (x : ℤ) : bit r x + bit r (x - 2*stride r) = 1 := by
  have hh : ∀ u v : ZMod 2, v ≠ u → u + v = 1 := by decide
  exact hh _ _ (toggle r x)

theorem lower (j r : Fin 7) (h : j < r) (x : ℤ) :
    bit j (x - stride r) = bit j x := by
  apply ZMod.val_injective
  apply Int.ofNat_inj.mp
  rw [bit_val,bit_val]
  fin_cases r <;> fin_cases j <;> first | contradiction | (norm_num [signedDigit,Tail.digit,stride]; omega)

end Circuit.Cross
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
