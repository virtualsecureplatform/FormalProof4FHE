module
public import FormalProof4FHE.TFHE.PBSSlopeMeanGraph
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Chronology
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
set_option exponentiation.threshold 1024

theorem first_loss (os : List Op) (o : Op) (hn : (graph n (o::os)).Nodup) (hg : (o::os).length ≤ 1356) :
    (stockLaw rows (n+1)).real (Set.ofPred (Slide.loss bits t os o)) ≤ 1/2^57 := by
  apply Gates.average _ _ (by positivity)
  intro k
  rw [← (Layer.reordered rows (n+1)).measureReal_eq (p := fun z => Slide.loss bits t os o (k,z))
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (by positivity)
  rintro ⟨e,r⟩
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product]
  have hu := mean bits k t e r os o hn hg
  simp only [← Finset.univ_product_univ,Finset.expect_product] at hu ⊢
  rw [Finset.expect_comm] at hu
  exact hu

theorem rank_bound (os : List Op) (hn : (graph n os).Nodup) (hg : os.length ≤ 1356) :
    (stockLaw rows (n+1)).real (Set.ofPred (broke bits t os)) ≤ os.length * (1/2^57) := by
  induction os with
  | nil =>
    simpa only [List.length_nil,Nat.cast_zero,zero_mul] using
      (Fiber.rank_bound bits rows t [] trivial (by decide))
  | cons o os ih =>
    have hu := ih (List.nodup_cons.mp (show
      (edge n os.length o :: graph n os).Nodup from hn)).2
      (by simp only [List.length_cons] at hg; omega)
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
      ((add_le_add hu (first_loss bits rows t os o hn hg)).trans ?_))
    · exact fun v hv => Slide.failed_step bits t os o v hv
    rw [List.length_cons,Nat.cast_succ]
    exact le_of_eq (by ring)
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
