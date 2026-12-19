module
public import FormalProof4FHE.TFHE.PBSFoldedCost
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Folded
open Double Triple.Dormant Fiber Smooth
def sufficient (q : Dyadic.Rate) (r d k l m z : ℕ) : Bool :=
  decide (55 ≤ d ∧ d ≤ 256 ∧ r ≤ 222 ∧ m ≤ 5517 ∧
    k*logTwoUpper ≤ RMS.gap q r d ∧ RMS.outputCost q r d k ≤ 1/2^z ∧
    overhead m ≤ l * (1/2^z - RMS.outputCost q r d k))

variable {q : Dyadic.Rate} {r g d k m n l z : ℕ}

theorem cover (hc : sufficient q r d k l m z) (hl : l ≤ g) (hg : g ≤ m) :
    within q r d k g (g * (1/2^z)) := by
  obtain ⟨h₀,hd,hr,hn,hu,hf,hb⟩ := of_decide_eq_true hc
  apply decide_eq_true
  refine ⟨h₀,hd,hr,hg.trans hn,hu,?_⟩
  have he := (mono hg).trans (hb.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (sub_nonneg.mpr hf)))
  rw [mul_sub] at he
  exact le_sub_iff_add_le.mp he

variable (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem interval (hc : sufficient q r d k l m z) (os : List Op) (h : Fiber.linked os)
    (hl : l ≤ os.length) (hg : os.length ≤ m) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      os.length * (1/2^z) := by
  have he := certified bits rows t (cover hc hl hg) os h le_rfl
  push_cast at he
  exact he
end Circuit.Folded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
