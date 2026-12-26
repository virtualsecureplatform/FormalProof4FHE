module
public import FormalProof4FHE.TFHE.PBSMirrorChoice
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
variable (k : Secret) (t : Twiddles) (R : RingTape) (r : RowWords)
  (a b : Tree) (reuse : Bool)
local notation "s" => secret k
local notation "S" => withRing (secret k) R
local notation "B" => second reuse a b

variable (i j : Bool) (W : SwitchMasks) (d : ℕ)

/-- The address test on a real gate, before any averaging.
Both operands may have been evaluated using the same words. -/
theorem exit (hi : Aggregate.close s d (run S t r W a) i)
    (hj : Aggregate.close s d (run S t r W B) j)
    (hn : ¬ inWindow s t R r a B i j W)
    (ht : FourStep.tests s t a b i j reuse R r W) :
    raised k t R r a b reuse d W := by
  let ct := query S t r a B W
  let v := fields (observed S t r a B W)
  have hc : Within (Native.phase S ct) (Gate.nand.center i j) (2/d) := by
    have he := Native.gate_margin (d := d) .nand hi hj
    rw [show Gate.nand.weight = 2 by rfl,Nat.cast_ofNat] at he
    exact he
  have ha : Address.alert d (Address.signal S ct W r v) :=
    not_not.mp fun h => hn (Address.window _ _ i j _ hc (Address.exact_terms S ct W r) h)
  refine ⟨ht.1,ht.2.resolve_left hn,?_⟩
  intro x hx hr
  refine Address.needed t k R ct W x d v hx ?_
  rw [hr]
  exact ha

theorem address_bound (rows : RowLaws stock) {d e : ℕ} (h : compatible d e) :
    (law rows).real {w | raised k t w.1 w.2.2 a b reuse d w.2.1} ≤
      2^23 * Address.price e k := by
  apply Gates.average _ _ (mul_nonneg (by positivity) (Address.price_nonneg e k))
  exact fun R => conditional k t R a b reuse rows e h
end Circuit.Mirror
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
