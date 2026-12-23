module
public import FormalProof4FHE.TFHE.PBSMergeOrigin
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Merge
open Triple.Dormant
variable (t : Twiddles) (b : Fin 1 → Bool) (rows : RowLaws stock)

theorem atom (k : Key) (z : Frame) :
    (inputLaw rows 1).real {m | state t b 0 k m = z} ≤ 1/(Fintype.card Off:ℝ) := by
  rw [inputLaw,Coupled.mean_left _ (fun x r => state t b 0 k (x,r) = z)]
  exact Coupled.avg_flag _ _ (by positivity) fun r => point t b k r z

theorem size : Fintype.card Frame ≤ 2786 * Fintype.card Off := by
  simp only [Frame,Off,Transport.Angles,RoundIdx,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  decide +kernel

/-- No cost for past visits is needed at entry. We even allow an
arbitrary dependence of the starting rotation cell on the angles. -/
theorem entry (P : Key → Inputs 1 → Prop) :
    moment (keys rows) (inputLaw rows 1) P (state t b 0) ≤ 2786 := by
  unfold moment
  refine le_trans (b := (Fintype.card Frame:ℝ) * (1/(Fintype.card Off:ℝ))) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Gates.average _ _ (by positivity)
    intro k
    apply Gates.average _ _ (by positivity)
    intro x
    refine (measureReal_mono ?_).trans (atom t b rows k (state t b 0 k x))
    exact fun _ h => h.2.2.symm
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  exact_mod_cast size

theorem forecast (P : ℕ → Key → Inputs 1 → Prop)
    (hp : ∀ i k m, P (i+1) k m → P i k m) (j : ℕ) :
    moment (keys rows) (inputLaw rows 1) (P j) (state t b j) ≤ 2786 +
      ∑ i ∈ Finset.range j, gain (keys rows) (inputLaw rows 1)
        (P (i+1)) (state t b i) (state t b (i+1)) :=
  (by_depth _ _ _ _ hp (stable t b) j).trans (add_le_add_left (entry t b rows (P 0)) _)
end Circuit.Merge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
