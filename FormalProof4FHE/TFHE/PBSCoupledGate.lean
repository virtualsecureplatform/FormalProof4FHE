module
public import FormalProof4FHE.TFHE.PBSCoupledRotation
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Coupled
open Triple.Dormant Energy

variable (q : Certificate) (s : Setup stock) (t : Twiddles) (a b : Tree) (i j : Bool)
  (rows : RowLaws stock)

variable (reuse : Bool)
local notation "B" => second reuse a b

def addressRisk (R : RingTape) (r : RowWords) (W : SwitchMasks) :=
  (Free (record (withRing s R) t r a B W) ∧ largeSwitch (withRing s R) t r a B W) ∨
    tailEvent s t R r a b reuse margin W ∨ jointEvent s t R r a b reuse W

theorem address_bound :
    (law rows).real {w | addressRisk s t a b reuse w.1 w.2.2 w.2.1} ≤ 322/2^54 := by
  apply Gates.average _ _ (by positivity)
  intro R
  have hh : (dist rows).real {w | Free (record (withRing s R) t w.2 a B w.1) ∧
      largeSwitch (withRing s R) t w.2 a B w.1} ≤ 1/2^53 := by
    have hp : MeasurePreserving Prod.swap ((rowDist rows).prod (uniform SwitchMasks))
        (dist rows) := Measure.measurePreserving_swap
    rw [← hp.hasLaw.measureReal_eq (p := fun w => Free (record (withRing s R) t w.2 a B w.1) ∧
      largeSwitch (withRing s R) t w.2 a B w.1) ((Set.to_countable _).measurableSet)]
    apply Gates.average _ _ (by positivity)
    intro r
    rw [uniform_mean]
    exact Direct.signed (withRing s R) t r a B
  have hu := (measureReal_union_le _ _).trans
    (add_le_add (ks_bound s t R a b reuse rows margin_ok) (moderate s t R a b reuse rows))
  exact (measureReal_union_le _ _).trans ((add_le_add hh hu).trans (by norm_num))

theorem classify (R : RingTape) (r : RowWords) (W : SwitchMasks) (d : ℕ) (hk : FitsKey joint s)
    (h : Aggregate.misses s t R r a B i j W d) (ht : tested s t R r a b i j W reuse) :
    addressRisk s t a b reuse R r W ∨ event s t R r a B i j W d := by
  rcases ht with ⟨hf,ht⟩|⟨hu,hn,hm⟩
  · by_cases hn : inWindow s t R r a B i j W
    · exact .inr ⟨hf,hn,rotate s t R r a B i j W d hk h hn⟩
    left
    by_cases hs : largeSwitch (withRing s R) t r a B W
    · exact .inl ⟨hf,hs⟩
    have hu := ht.resolve_left hn
    rcases outside_inputs s t R r a B i j W hk ⟨h.1,h.2.1⟩ hs hn with hq|⟨hm,hq⟩
    · exact .inr (.inl ⟨hu,hq⟩)
    exact .inr (.inr ⟨hf,hm,hu,hq⟩)
  have hs : ¬ largeSwitch (withRing s R) t r a B W := by
    have he := low_mid (withRing s R) t r (query (withRing s R) t r a B W) W hm
    exact not_not.mpr (he.trans (by norm_num))
  exact .inl (.inr (.inl ⟨hu,(outside_inputs s t R r a B i j W hk ⟨h.1,h.2.1⟩ hs hn).resolve_right
    (fun he => hm he.1)⟩))

theorem local_bound (hc : accepts q) (hl : FitsKey q.limits s) (hk : FitsKey joint s)
    (ha : ActiveKey s) :
    (law rows).real (Set.ofPred (Aggregate.paid s t a b i j reuse q.limits.d)) ≤ probability q := by
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (address_bound s t a b rows reuse)
      (rotation_bound q s t a B i j rows hc hl ha)).trans ?_))
  · exact fun w h => classify s t a b i j reuse w.1 w.2.2 w.2.1 _ hk h.1 h.2
  unfold probability
  linarith

end Coupled
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
