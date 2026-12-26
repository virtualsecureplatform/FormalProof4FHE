module
public import FormalProof4FHE.TFHE.PBSSlideRank
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slide
open Double Triple.Dormant Fiber

set_option exponentiation.threshold 1024
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem joint (os : List Op) (h : check n os) (hn : os.length ≤ 847) :
    (stockLaw rows (n+1)).real {v | Layer.missed bits t v os} ≤
      1/2^44 + 1/2^630 + os.length * (1/2^79 + 33/2^50) := by
  refine (via_rank bits rows t os).trans
    ((add_le_add_right (rank_bound bits rows t os h hn) _).trans ?_)
  exact le_of_eq (by ring)

theorem used43 (os : List Op) (h : check n os) (hn : os.length ≤ 847) :
    (stockLaw rows (n+1)).real {v | Layer.missed bits t v os} ≤ os.length * (1/2^43) := by
  cases os with
  | nil => simp [Layer.missed]
  | cons o os =>
    have hg : (1:ℝ) ≤ (o::os).length := by simp
    have hh : (1:ℝ)/2^630 ≤ 1/2^50 := by gcongr <;> norm_num
    exact (joint bits rows t _ h hn).trans (by linarith)

theorem outputs43 (os : List Op) (h : check n os) (hn : os.length ≤ 847) :
    (stockLaw rows (n+1)).real (Set.ofPred (Layer.outputFailure bits t os)) ≤
      os.length * (1/2^43) :=
  (measureReal_mono fun v hv => Layer.output_missed bits t os v hv).trans
    (used43 bits rows t os h hn)


theorem used29 (os : List Op) (h : check n os) (hn : os.length ≤ 29) :
    (stockLaw rows (n+1)).real {v | Layer.missed bits t v os} ≤ 1/2^40 := by
  have hg : (os.length:ℝ) ≤ 29 := by exact_mod_cast hn
  exact (joint bits rows t os h (by omega)).trans (by linarith)



theorem present (os : List Op) (o : Op) (h : check n (o::os)) (hn : (o::os).length ≤ 847) :
    (stockLaw rows (n+1)).real (Set.ofPred (Layer.failedHere bits t os o)) ≤
      ((o::os).length + 32:ℝ)/2^50 := by
  have hb := (measureReal_union_le _ _).trans
    (add_le_add (Slide.rank_bound bits rows t _ h hn) (paid_bound bits rows t os o))
  refine (measureReal_mono ?_).trans (hb.trans (le_of_eq (by ring)))
  intro v hv
  rcases local_split bits t os o v hv.2 with (hk|hr)|hp
  · exact False.elim (hv.1 hk)
  · exact .inl hr
  exact .inr hp

theorem local40 (os : List Op) (o : Op) (h : check n (o::os)) (hn : (o::os).length ≤ 847) :
    (stockLaw rows (n+1)).real (Set.ofPred (localMiss bits t os o)) ≤ 1/2^40 := by
  let μ := stockLaw rows (n+1)
  have hk : μ.real {w | exceptional w.1} ≤ 1/2^44 + 1/2^630 := by
    have he : HasLaw Prod.fst (uniform Secret) μ := measurePreserving_fst.hasLaw
    rw [he.measureReal_eq (p := exceptional) ((Set.to_countable _).measurableSet)]
    exact secret_bound rows
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hk (present bits rows t os o h hn)).trans ?_))
  · exact fun v hv => or_iff_not_imp_left.mpr fun he => ⟨he,hv⟩
  have hl : ((o::os).length:ℝ) ≤ 847 := by exact_mod_cast hn
  linarith

end Circuit.Slide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
