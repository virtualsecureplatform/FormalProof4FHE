module
public import FormalProof4FHE.TFHE.PBSAngleCountBill
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.AngleCount
open Triple.Dormant Double Fiber
open Margin (Quote usage)
set_option exponentiation.threshold 8192
variable {n d g l m z : ℕ} (Q : Quote d)
variable (bits : Fin (n+1) → Bool) (laws : RowLaws stock) (t : Twiddles)

def enough_range (lo hi b : ℕ) : Bool :=
  decide (55 ≤ d ∧ d ≤ 256 ∧ hi ≤ 5517 ∧ usage Q ≤ 1/2^b ∧
    overhead hi ≤ lo * (1/2^b - usage Q))

theorem cover (hc : enough_range Q l m z) (hl : l ≤ g) (hg : g ≤ m) :
    fits Q g (g * (1/2^z)) := by
  obtain ⟨h₀,hd,hn,hf,hb⟩ := of_decide_eq_true hc
  apply decide_eq_true
  refine ⟨h₀,hd,hg.trans hn,?_⟩
  have he := (mono hg).trans (hb.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (sub_nonneg.mpr hf)))
  rw [mul_sub] at he
  exact le_sub_iff_add_le.mp he

theorem interval (hc : enough_range Q 1 l z) (hf : enough_range Q (l+1) m z)
    (os : List Op) (h : Fiber.linked os) (hg : os.length ≤ m) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      os.length * (1/2^z) := by
  by_cases he : os.length = 0
  · rw [Margin.nil bits laws t (of_decide_eq_true hc).1 _ he,he,Nat.cast_zero,zero_mul]
  have hb : fits Q os.length (os.length*(1/2^z)) := by
    by_cases hl : os.length ≤ l
    · exact cover Q hc (by omega) hl
    exact cover Q hf (by omega) hg
  have hp := enough_link Q bits laws t hb os h le_rfl
  push_cast at hp
  exact hp
end Circuit.AngleCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
