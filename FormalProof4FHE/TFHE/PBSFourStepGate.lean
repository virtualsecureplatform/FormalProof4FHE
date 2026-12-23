module
public import FormalProof4FHE.TFHE.PBSFourStepSwitch
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace FourStep
open Triple.Dormant

variable (s : Setup stock) (t : Twiddles) (a b : Tree) (i j : Bool)
  (rows : RowLaws stock) (reuse : Bool)
local notation "B" => second reuse a b

def addressRisk (R : RingTape) (r : RowWords) (W : SwitchMasks) :=
  (Stride.Shiftable (record (withRing s R) t r a B W) ∧ Stride.large (withRing s R) t r a B W) ∨
    ks s t R r a b W reuse

theorem address_bound :
    (law rows).real {w | addressRisk s t a b reuse w.1 w.2.2 w.2.1} ≤ 48/2^50 := by
  apply Gates.average _ _ (by positivity)
  intro R
  have hh : (dist rows).real {w | Stride.Shiftable (record (withRing s R) t w.2 a B w.1) ∧
      Stride.large (withRing s R) t w.2 a B w.1} ≤ 1/2^45 := by
    have hp : MeasurePreserving Prod.swap ((rowDist rows).prod (uniform SwitchMasks))
        (dist rows) := Measure.measurePreserving_swap
    rw [← hp.hasLaw.measureReal_eq (p := fun w => Stride.Shiftable (record (withRing s R) t w.2 a B w.1) ∧
      Stride.large (withRing s R) t w.2 a B w.1) ((Set.to_countable _).measurableSet)]
    apply Gates.average _ _ (by positivity)
    intro r
    rw [uniform_mean]
    exact Stride.signed (withRing s R) t r a B
  exact (measureReal_union_le _ _).trans ((add_le_add hh
    (FourStep.ks_bound s t R a b reuse rows)).trans (by norm_num))

def tests (R : RingTape) (r : RowWords) (W : SwitchMasks) :=
  Stride.Shiftable (record (withRing s R) t r a B W) ∧
    (inWindow s t R r a B i j W ∨ allowed4 s t R r a b reuse W)

def paid (d : ℕ) (w : Sample) :=
  let S := withRing s w.1
  Aggregate.close s 55 (run S t w.2.2 w.2.1 a) i ∧
    Aggregate.close s 55 (run S t w.2.2 w.2.1 B) j ∧
    ¬ Aggregate.close s d (run S t w.2.2 w.2.1 (.gate a B)) (Gate.nand.truth i j) ∧
    tests s t a b i j reuse w.1 w.2.2 w.2.1

theorem classify (d : ℕ) (hk : FitsKey joint s) (w : Sample) (h : paid s t a b i j reuse d w) :
    addressRisk s t a b reuse w.1 w.2.2 w.2.1 ∨
      event s t w.1 w.2.2 a B i j w.2.1 d := by
  obtain ⟨hi,hj,ho,hf,ht⟩ := h
  by_cases hn : inWindow s t w.1 w.2.2 a B i j w.2.1
  · refine .inr ⟨hf,hn,Coupled.rotate s t _ _ a B i j _ d hk ?_ hn⟩
    exact ⟨Aggregate.weaken s (Circuit.Radius.shrink (by decide) (by decide) hi),
      Aggregate.weaken s (Circuit.Radius.shrink (by decide) (by decide) hj),ho⟩
  left
  by_cases hs : Stride.large (withRing s w.1) t w.2.2 a B w.2.1
  · exact .inl ⟨hf,hs⟩
  exact .inr ⟨ht.resolve_left hn,outside s t _ _ a B i j _ hk hi hj hs hn⟩

def cost (q : Coupled.Certificate) : ℝ := 48/2^50 + 511 * (2/2^q.bits + 9/2^63)

theorem local_bound (q : Coupled.Certificate) (hc : Coupled.accepts q)
    (hl : FitsKey q.limits s) (hk : FitsKey joint s) (ha : ActiveKey s) :
    (law rows).real (Set.ofPred (paid s t a b i j reuse q.limits.d)) ≤ cost q :=
  (measureReal_mono fun w h => classify s t a b i j reuse _ hk w h).trans
    ((measureReal_union_le _ _).trans (add_le_add
      (FourStep.address_bound s t a b rows reuse)
      (rotation_bound q s t a B i j rows hc hl ha)))

end FourStep
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
