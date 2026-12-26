module
public import FormalProof4FHE.TFHE.PBSPairedJoin
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Paired
open Triple.Dormant Energy
set_option exponentiation.threshold 8192
def pays (d : ℕ) (a b u : ℝ) :=
  0 < a ∧ 0 < b ∧ 0 ≤ u ∧ ∃ q n, n ≤ 1003 ∧ a*b*bill d q n ≤ u^3

theorem budget {d n : ℕ} {a b c u : ℝ} {q : Dyadic.Rate}
    (hn : n ≤ 1003) (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ u)
    (h : Dyadic.bill q n d ≤ c)
    (hc : a*b*(1/2^2075 + (1081/2^200 + c)) ≤ u^3) :
    pays d a b u :=
  ⟨ha,hb,ht,q,n,hn, (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (add_le_add le_rfl h)) (mul_pos ha hb).le).trans hc⟩

theorem price42 : pays 42 (2^30) (2^30) (3/2^42) :=
  budget (by decide) (by positivity) (by positivity) (by positivity) Dyadic.bill42 (by norm_num)

theorem price44 : pays 44 (2^20) (2^20) (3/2^42) :=
  budget (by decide) (by positivity) (by positivity) (by positivity) Dyadic.bill44 (by norm_num)

theorem price46 : pays 46 (2^12) (2^12) (3/2^42) :=
  budget (by decide) (by positivity) (by positivity) (by positivity) Dyadic.bill46 (by norm_num)

theorem price48 : pays 48 (2^5) (2^5) (3/2^42) :=
  budget (by decide) (by positivity) (by positivity) (by positivity) Dyadic.bill48 (by norm_num)

theorem two42 : pays 42 8357 8357 (1/2^52) :=
  budget (by decide) (by positivity) (by positivity) (by positivity) Dyadic.bill42 (by norm_num)

theorem two44 : pays 44 8357 8357 (1/2^45) :=
  budget (by decide) (by positivity) (by positivity) (by positivity) Dyadic.bill44 (by norm_num)
end Circuit.Paired
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
