module
public import FormalProof4FHE.TFHE.PBSRenewalRisk
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Renewal
open Triple.Dormant Energy
set_option exponentiation.threshold 8192
open Merge (Frame Key)
variable (rows : RowLaws stock) (t : Twiddles) (z : Frame) (i : Bool) (d : ℕ)
  (q : Dyadic.Rate) (n : ℕ)
local notation "μ" => Merge.keys rows

theorem locate (hd : 42 ≤ d) (a : Key) (h : Merge.alert t z i d a) :
    Merge.silent t z a ∨ missed t z z i i d a := by
  by_cases ha : active (Interior.combined t z z a)
  · have hs := Radius.shrink (by decide : 0 < 42) hd h.2.1
    exact Or.inr ⟨not_not.mp (not_or.mp h.1).2,hs,hs,ha,h.2.2⟩
  exact Or.inl ha

def bill := 1/2^2075 + (545/2^200 + Dyadic.bill q n d)

theorem reference (hd : 42 ≤ d) (hn : n ≤ 1003) :
    (𝔼 z, (μ).real (Set.ofPred (Merge.alert t z i d))) ≤ bill d q n := by
  have hh (z : Frame) :
      (μ).real (Set.ofPred (Merge.alert t z i d)) ≤
        (μ).real (Set.ofPred (Merge.silent t z)) + (545/2^200 + Dyadic.bill q n d) :=
    (measureReal_mono (fun a h => locate t z i d hd a h)
      (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
        (add_le_add le_rfl (diagonal rows t z i d q n hn)))
  refine (Finset.expect_le_expect fun z _ => hh z).trans ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  exact add_le_add_left (Merge.quiet_keys rows t) _
end Circuit.Renewal
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
