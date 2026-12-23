module
public import FormalProof4FHE.TFHE.PBSBranchScore
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Branch
open Double Triple.Dormant Fiber Slide

variable (s : Setup stock) (t : Twiddles) (a b : Tree) (i j : Bool)
  (reuse : Bool) (d : ℕ) (w : Sample)
local notation "S" => withRing s (Prod.fst w)
local notation "R" => (Prod.fst w)
local notation "r" => (Prod.snd (Prod.snd w))
local notation "W" => (Prod.fst (Prod.snd w))
local notation "B" => second reuse a b
local notation "moves" => Stride.Shiftable (record S t r a B W)
local notation "nearby" => inWindow s t R r a B i j W
local notation "big" => Stride.large S t r a B W
local notation "roots" => FourStep.allowed4 s t R r a b reuse W
local notation "excess" => exceeds s (query S t r a B W) (FourStep.budget stock) r

def measured :=
  FourStep.addressRisk s t a b reuse R r W ∨ FourStep.event s t R r a B i j W d

/-- The three remaining cases are disjoint. Each requires a large
error in the corresponding part of the actual execution. -/
def gap :=
  ¬ measured s t a b i j reuse d w ∧
    ((nearby ∧ ¬moves ∧ Coupled.large d (current s t r a B R W) R r) ∨
      (¬nearby ∧ big ∧ ¬moves) ∨ (¬nearby ∧ ¬big ∧ excess ∧ ¬roots))

theorem classify (hk : FitsKey joint s)
    (hi : Aggregate.close s 55 (run S t r W a) i)
    (hj : Aggregate.close s 55 (run S t r W B) j)
    (ho : ¬ Aggregate.close s d (run S t r W (.gate a B)) (Gate.nand.truth i j)) :
    measured s t a b i j reuse d w ∨ gap s t a b i j reuse d w := by
  apply or_iff_not_imp_left.mpr
  intro hn
  refine ⟨hn,?_⟩
  by_cases he : nearby
  · have hg := Coupled.rotate s t R r a B i j W d hk
      ⟨Aggregate.weaken s (Radius.shrink (by decide) (by decide) hi),
        Aggregate.weaken s (Radius.shrink (by decide) (by decide) hj),ho⟩ he
    exact .inl ⟨he,fun hm => hn (.inr ⟨hm,he,hg⟩),hg⟩
  by_cases hh : big
  · exact .inr (.inl ⟨he,hh,fun hm => hn (.inl (.inl ⟨hm,hh⟩))⟩)
  have hx := FourStep.outside s t R r a B i j W hk hi hj hh he
  exact .inr (.inr ⟨he,hh,hx,fun h => hn (.inl (.inr ⟨h,hx⟩))⟩)

theorem measured_bound (rows : RowLaws stock) (q : Coupled.Certificate) (hc : Coupled.accepts q)
    (hl : FitsKey q.limits s) (ha : ActiveKey s) :
    (law rows).real (Set.ofPred (measured s t a b i j reuse q.limits.d)) ≤ FourStep.cost q :=
  (measureReal_union_le _ _).trans (add_le_add
    (FourStep.address_bound s t a b rows reuse)
    (FourStep.rotation_bound q s t a B i j rows hc hl ha))

end Circuit.Branch
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
