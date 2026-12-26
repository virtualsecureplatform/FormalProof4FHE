module
public import FormalProof4FHE.TFHE.PBSRMSTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.RMS
open Triple.Dormant Circuit.Dyadic
open Mirror (accepted compatible raised address_bound)
variable (q : Dyadic.Rate) (n : ℕ) (k : Secret) (t : Twiddles) (a b : Tree) (i j : Bool) (reuse : Bool)
    (rows : RowLaws stock) (d : ℕ)
local notation "S" => secret k
local notation "B" => second reuse a b

def price (u d : ℕ) (k : Secret) := 2^23 * Address.price u k + cost q n d k
def total (u d : ℕ) := 2^23 * Address.bill u + bill q n d

theorem price_nonneg (u : ℕ) : 0 ≤ price q n u d k :=
  add_nonneg (mul_nonneg (by positivity) (Address.price_nonneg _ _)) (by unfold cost;positivity)

theorem mean (u : ℕ) : (𝔼 k, price q n u d k) ≤ total q n u d := by
  simp only [price,Finset.expect_add_distrib,← Finset.mul_expect]
  exact add_le_add (mul_le_mul_of_nonneg_left (Address.average _) (by positivity)) (rate q n _)

theorem gate {p u : ℕ} (hp : 42 ≤ p) (hc : compatible p u)
    (he₀ : n ≤ 222) (ha : ActiveKey S) :
    (law rows).real {w | ¬Spectral.heavy S w.1 ∧ accepted p S t a b i j reuse d w} ≤ price q n u d k := by
  have he := measureReal_union_le (μ := law rows)
    {w | raised k t w.1 w.2.2 a b reuse p w.2.1}
    {w | Spectral.event S t w.1 w.2.2 a B i j w.2.1 d}
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (he.trans (add_le_add
    (address_bound k t a b reuse rows hc)
    (rotation_bound q n d S t a B i j rows he₀ ha)))
  rintro w ⟨hg,hi,hj,hn,hf⟩
  by_cases hw : inWindow S t w.1 w.2.2 a B i j w.2.1
  · exact Or.inr ⟨hf.1,hw,Spectral.rotate S t w.1 w.2.2 a B i j w.2.1 d
      ⟨Radius.shrink (by decide) hp hi,Radius.shrink (by decide) hp hj,hn⟩ hg hw⟩
  exact Or.inl (Mirror.exit k t _ _ a b reuse i j _ p hi hj hw hf)
end Circuit.RMS
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
