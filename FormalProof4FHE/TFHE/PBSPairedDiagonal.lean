module
public import FormalProof4FHE.TFHE.PBSPairedLocal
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
variable (rows : RowLaws stock) (t : Twiddles) (i : Bool) (d : ℕ)
  (q : Dyadic.Rate) (n : ℕ)
local notation "μ" => Merge.keys rows

theorem diagonal (hn : n ≤ 1003) :
    (𝔼 z, (μ).real (Set.ofPred (reject t i i d (z,z)))) ≤ bill d q n := by
  have hh (z) :
      (μ).real (Set.ofPred (reject t i i d (z,z))) ≤
        (μ).real (Set.ofPred (Merge.silent t z)) + (1081/2^200 + Dyadic.bill q n d) :=
    (measureReal_mono (fun a h => classify t i i d (z,z) a h)
      (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
        (add_le_add le_rfl (Renewal.pair rows t z z i i d q n hn)))
  refine (Finset.expect_le_expect fun z _ => hh z).trans ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  exact add_le_add_left (Merge.quiet_keys rows t) _

theorem fixed (z : Frame) (j : Bool) (hn : n ≤ 1003) :
    (𝔼 w, (μ).real (Set.ofPred (reject t i j d (z,w)))) ≤ bill d q n := by
  refine le_trans ?_ (one_side rows t j i d q n z hn)
  apply Finset.expect_le_expect
  intro w _
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro a h
  refine ⟨h.1,h.2.2.1,h.2.1,fun hc => h.2.2.2 ?_⟩
  have he : Interior.combined t z w a = Interior.combined t w z a := by
    unfold Interior.combined
    exact swap_query _ _
  have ht : Gate.nand.truth j i = Gate.nand.truth i j := by cases i <;> cases j <;> rfl
  rw [Renewal.transition,he,←ht]
  exact hc
end Circuit.Paired
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
