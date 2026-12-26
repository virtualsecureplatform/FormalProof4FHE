module
public import FormalProof4FHE.TFHE.PBSMirrorRotate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mirror
open Triple.Dormant
open Address (LowFields)
variable (k : Secret) (t : Twiddles) (a b : Tree) (i j : Bool) (reuse : Bool)
    (rows : RowLaws stock) (d : ℕ)
local notation "S" => secret k
local notation "B" => second reuse a b

def price (u d : ℕ) (k : Secret) := 2^23 * Address.price u k + cost d k
def total (u d : ℕ) := 2^23 * Address.bill u + bill d

theorem price_nonneg (u : ℕ) : 0 ≤ price u d k :=
  add_nonneg (mul_nonneg (by positivity) (Address.price_nonneg _ _)) (by unfold cost;positivity)

theorem mean (u : ℕ) : (𝔼 k, price u d k) ≤ total u d := by
  simp only [price,Finset.expect_add_distrib,← Finset.mul_expect]
  exact add_le_add (mul_le_mul_of_nonneg_left (Address.average _) (by positivity)) (rate _)

def accepted (p : ℕ) (s : Setup stock) (t : Twiddles) (a b : Tree) (i j : Bool)
    (reuse : Bool) (d : ℕ) (w : Sample) :=
  let z := withRing s w.1
  Aggregate.close s p (run z t w.2.2 w.2.1 a) i ∧
    Aggregate.close s p (run z t w.2.2 w.2.1 (second reuse a b)) j ∧
    ¬ Aggregate.close s d (run z t w.2.2 w.2.1 (.gate a (second reuse a b))) (Gate.nand.truth i j) ∧
    FourStep.tests s t a b i j reuse w.1 w.2.2 w.2.1

theorem gate {p u : ℕ} (hp : 42 ≤ p) (hc : compatible p u)
    (hk : FitsKey joint S) (ha : ActiveKey S) :
    (law rows).real (Set.ofPred (accepted p S t a b i j reuse d)) ≤ price u d k := by
  have he := measureReal_union_le (μ := law rows)
    {w | raised k t w.1 w.2.2 a b reuse p w.2.1}
    {w | FourStep.event S t w.1 w.2.2 a B i j w.2.1 d}
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (he.trans (add_le_add
    (address_bound k t a b reuse rows hc)
    (rotation_bound d S t a B i j rows ha)))
  rintro w ⟨hi,hj,hn,hf⟩
  by_cases hw : inWindow S t w.1 w.2.2 a B i j w.2.1
  · exact Or.inr ⟨hf.1,hw,Coupled.rotate S t w.1 w.2.2 a B i j w.2.1 d hk
      ⟨Radius.shrink (by decide) hp hi,Radius.shrink (by decide) hp hj,hn⟩ hw⟩
  exact Or.inl (exit k t _ _ a b reuse i j _ p hi hj hw hf)
end Circuit.Mirror
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
