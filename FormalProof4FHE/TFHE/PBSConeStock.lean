module
public import FormalProof4FHE.TFHE.PBSConeRisk
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cone
open Double Triple.Dormant

set_option exponentiation.threshold 1024
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem covered (d : ℕ) (hd : d ≤ 847) (os : List Op) (h : accepts n d os) (v : Batch (n+1)) :
    ¬ remainder bits t v os := by
  induction os with
  | nil => exact id
  | cons o os ih =>
    rw [remainder]
    exact not_or.mpr ⟨ih h.1,fun hg => hg.1 (fits_mono h.2 hd)⟩

theorem joint (d : ℕ) (hd : d ≤ 847) (os : List Op) (h : accepts n d os) :
    (stockLaw rows (n+1)).real {v | Layer.missed bits t v os} ≤
      1/2^44 + 1/2^630 + os.length * (1/2^79) + (total n os:ℝ)/2^50 := by
  have he : {v | remainder bits t v os} = ∅ :=
    Set.eq_empty_of_forall_notMem (covered bits t d hd os h)
  simpa only [he,measureReal_empty,add_zero] using split_bound bits rows t os

theorem local40 (os : List Op) (o : Op) (h : fits n 847 os o) :
    (stockLaw rows (n+1)).real (Set.ofPred (Fiber.localMiss bits t os o)) ≤ 1/2^40 := by
  rcases h with hs|⟨hl,hc⟩
  · let μ := stockLaw rows (n+1)
    have hk : μ.real {w | exceptional w.1} ≤ 1/2^44 + 1/2^630 := by
      have he : HasLaw Prod.fst (uniform Secret) μ := measurePreserving_fst.hasLaw
      rw [he.measureReal_eq (p := exceptional) ((Set.to_countable _).measurableSet)]
      exact secret_bound rows
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
      ((add_le_add hk (Layer.here bits rows t os o hs)).trans (by norm_num)))
    exact fun v hv => or_iff_not_imp_left.mpr fun he => ⟨he,hv⟩
  exact (measureReal_mono fun v hv => (local_eq bits t os o v).mpr hv).trans
    (Slide.local40 bits rows t _ _ hc hl)

theorem counted (d : ℕ) (hd : d ≤ 847) (os : List Op) (h : accepts n d os) :
    (stockLaw rows (n+1)).real {v | Layer.missed bits t v os} ≤
      (os.length:ℝ) * (97 + (max d 9 : ℕ))/2^50 := by
  cases os with
  | nil => simp [Layer.missed]
  | cons o os =>
    have hh : (1:ℝ)/2^630 ≤ 1/2^51 := by gcongr <;> norm_num
    have hu : (total n (o::os):ℝ) ≤ ((o::os).length:ℝ) * (32 + (max d 9 : ℕ)) := by
      exact_mod_cast total_le n d _ h
    have hl : (1:ℝ) ≤ (o::os).length := by simp
    exact (joint bits rows t d hd _ h).trans (by linarith)

end Circuit.Cone
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
