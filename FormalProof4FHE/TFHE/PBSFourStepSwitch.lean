module
public import FormalProof4FHE.TFHE.PBSFourStepMargin
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace FourStep
open Triple.Dormant

variable (s : Setup stock) (t : Twiddles) (R : RingTape) (r : RowWords)
  (a b : Tree) (i j : Bool) (W : SwitchMasks)
local notation "S" => withRing s R

theorem outside (hk : FitsKey joint s) (hi : Aggregate.close s 55 (run S t r W a) i)
    (hj : Aggregate.close s 55 (run S t r W b) j)
    (hs : ¬ Stride.large S t r a b W) (hn : ¬ inWindow s t R r a b i j W) :
    exceeds s (query S t r a b W) (budget stock) r := by
  let m := program s t R W hk (query S t r a b W)
  have h : Within (Native.phase s (query S t r a b W)) (Gate.nand.center i j) (2/55) := by
    have he := Native.gate_margin (d := 55) .nand hi hj
    rw [show Gate.nand.weight = 2 by rfl,Nat.cast_ofNat,Nat.cast_ofNat] at he
    exact he
  intro x hx hr
  apply le_of_not_gt
  intro he
  apply hn
  have ht : |∑ u, (current s t r a b R W).addr.term u| ≤ 1560/65536 := not_not.mp hs
  unfold inWindow
  rw [addr_eq s t R r a b W hk x hx hr] at ht ⊢
  exact address_near _ _ (m.toLookup admissible) admissible x h he ht

variable (reuse : Bool) (rows : RowLaws stock)
local notation "B" => second reuse a b
def ks :=
  allowed4 s t R r a b reuse W ∧ exceeds s (query S t r a B W) (budget stock) r

theorem ks_bound :
    (dist rows).real {w | ks s t R w.2 a b w.1 reuse} ≤ 1/2^46 := by
  let g := fun w : (Vector × Vector) × RowWords =>
    ∃ z, exceeds s (possibilities s t R w.2 a b reuse w.1 z) (budget stock) w.2
  refine (compare_draw (rowDist rows) _ g ?_).trans ?_
  · intro x
    exact draw s t R x a b reuse (fun ct => exceeds s ct (budget stock) x)
  apply Gates.average _ _ (by positivity)
  intro p
  exact (choice_bound s t R a b reuse rows p budget_ok).trans (by norm_num)

end FourStep
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
