module
public import FormalProof4FHE.TFHE.PBSMarginLimit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Margin
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
open Mirror (accepted compatible raised address_bound)
variable {d : ℕ} {c : ℝ} (L : Limit d c) (k : Secret) (t : Twiddles)
  (a b : Tree) (i j : Bool) (reuse : Bool) (laws : RowLaws stock)
local notation "S" => secret k
local notation "B" => second reuse a b

def atKey (u : ℕ) := 2^23 * Address.price u k + L.atKey k

theorem key_nonneg (u : ℕ) : 0 ≤ atKey L k u :=
  add_nonneg (mul_nonneg (by positivity) (Address.price_nonneg _ _)) (L.nonnegative _)

theorem average (u : ℕ) : (𝔼 k, atKey L k u) ≤ 2^23 * Address.bill u + c := by
  simp only [atKey,Finset.expect_add_distrib,← Finset.mul_expect]
  exact add_le_add (mul_le_mul_of_nonneg_left (Address.average _) (by positivity)) L.mean

theorem gate {p u : ℕ} (hp : 42 ≤ p) (hc : compatible p u) (ha : ActiveKey S) :
    (law laws).real {w | ¬Spectral.heavy S w.1 ∧ accepted p S t a b i j reuse d w} ≤ atKey L k u := by
  have he := measureReal_union_le (μ := law laws)
    {w | raised k t w.1 w.2.2 a b reuse p w.2.1}
    {w | Spectral.event S t w.1 w.2.2 a B i j w.2.1 d}
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (he.trans (add_le_add
    (address_bound k t a b reuse laws hc) (rotation_bound L k t i j laws a B ha)))
  rintro w ⟨hg,hi,hj,hn,hf⟩
  by_cases hw : inWindow S t w.1 w.2.2 a B i j w.2.1
  · exact Or.inr ⟨hf.1,hw,Spectral.rotate S t w.1 w.2.2 a B i j w.2.1 d
      ⟨Radius.shrink (by decide) hp hi,Radius.shrink (by decide) hp hj,hn⟩ hg hw⟩
  exact Or.inl (Mirror.exit k t _ _ a b reuse i j _ p hi hj hw hf)
end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
