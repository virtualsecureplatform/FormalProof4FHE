module
public import FormalProof4FHE.TFHE.PBSChronologyLoss
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Chronology
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
set_option exponentiation.threshold 1024

/-- No length cutoff is needed for the comparison. Only the numerical
corollaries restrict the size of the graph. -/
theorem first_loss (os : List Op) (o : Op) (hn : (graph n (o::os)).Nodup) :
    (stockLaw rows (n+1)).real (Set.ofPred (Slide.loss bits t os o)) ≤ 2^os.length/2^637 := by
  apply Gates.average _ _ (by positivity)
  intro k
  rw [← (Layer.reordered rows (n+1)).measureReal_eq (p := fun z => Slide.loss bits t os o (k,z))
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (by positivity)
  rintro ⟨e,r⟩
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product]
  have hu := mean bits k t e r os o hn
  simp only [← Finset.univ_product_univ,Finset.expect_product] at hu ⊢
  rw [Finset.expect_comm] at hu
  exact hu

theorem rank_bound (os : List Op) (hn : (graph n os).Nodup) :
    (stockLaw rows (n+1)).real (Set.ofPred (broke bits t os)) ≤ (2^os.length-1)/2^637 := by
  induction os with
  | nil =>
    simpa only [List.length_nil,pow_zero,sub_self,zero_div,Nat.cast_zero,zero_mul] using
      (Fiber.rank_bound bits rows t [] trivial (by decide))
  | cons o os ih =>
    have hu := ih (List.nodup_cons.mp (show
      (edge n os.length o :: graph n os).Nodup from hn)).2
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
      ((add_le_add hu (first_loss bits rows t os o hn)).trans ?_))
    · exact fun v hv => Slide.failed_step bits t os o v hv
    rw [List.length_cons,pow_succ]
    exact le_of_eq (by ring)

def stepTest (n : ℕ) : Star.TestStep := fun os o =>
  decide (os.length ≤ 587 ∧ (graph n (o::os)).Nodup) || Star.step n os o

theorem valid : Star.valid n (stepTest n) := by
  intro b r t os o h
  rcases Bool.or_eq_true_iff.mp h with hh|hh
  · obtain ⟨hl,hn⟩ := of_decide_eq_true hh
    refine (first_loss b r t os o hn).trans ?_
    exact (div_le_div_of_nonneg_right (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hl)
      (by positivity : (0:ℝ) ≤ 2^637)).trans (by norm_num)
  exact Star.step_valid _ _ _ _ _ hh
end Circuit.Chronology
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
