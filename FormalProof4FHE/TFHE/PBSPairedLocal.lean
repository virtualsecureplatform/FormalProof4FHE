module
public import FormalProof4FHE.TFHE.PBSPairedIdle
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Paired
open Triple.Dormant Energy
open Merge (Frame Key)
set_option exponentiation.threshold 8192
variable (rows : RowLaws stock) (t : Twiddles) (i j : Bool) (d : ℕ)
  (q : Dyadic.Rate) (n : ℕ)
local notation "μ" => Merge.keys rows

def reject (p : Frame × Frame) (a : Key) :=
  ActiveKey (secret a.1) ∧
  Aggregate.close (secret a.1) 42 (Merge.result t a p.1) i ∧
  Aggregate.close (secret a.1) 42 (Merge.result t a p.2) j ∧
  ¬Aggregate.close (secret a.1) d (Renewal.transition t p.1 p.2 a) (Gate.nand.truth i j)

def bill := 1/2^2075 + (1081/2^200 + Dyadic.bill q n d)

theorem classify (p : Frame × Frame) (a : Key) (h : reject t i j d p a) :
    silent t p.1 p.2 a ∨ Renewal.missed t p.1 p.2 i j d a := by
  by_cases ha : active (Interior.combined t p.1 p.2 a)
  · exact Or.inr ⟨h.1,h.2.1,h.2.2.1,ha,h.2.2.2⟩
  exact Or.inl ha

theorem one_side (w : Frame) (hn : n ≤ 1003) :
    (𝔼 z, (μ).real (Set.ofPred (reject t i j d (z,w)))) ≤ bill d q n := by
  have hh (z) :
      (μ).real (Set.ofPred (reject t i j d (z,w))) ≤
        (μ).real (Set.ofPred (silent t z w)) + (1081/2^200 + Dyadic.bill q n d) :=
    (measureReal_mono (fun a h => classify t i j d (z,w) a h)
      (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
        (add_le_add le_rfl (Renewal.pair rows t z w i j d q n hn)))
  refine (Finset.expect_le_expect fun z _ => hh z).trans ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  exact add_le_add_left (quiet_keys rows t w) _

theorem pair (hn : n ≤ 1003) :
    (𝔼 p, (μ).real (Set.ofPred (reject t i j d p))) ≤ bill d q n := by
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun w _ => one_side rows t i j d q n w hn
end Circuit.Paired
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
