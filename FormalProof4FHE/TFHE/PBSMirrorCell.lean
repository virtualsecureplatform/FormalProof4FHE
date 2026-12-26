module
public import FormalProof4FHE.TFHE.PBSMirrorExit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mirror
open Triple.Dormant
open Address (LowFields)
set_option exponentiation.threshold 2048
open Coupled (extreme)
open Energy
open Tilt (charge threshold)
variable (d : ℕ) (s : Setup stock) (t : Twiddles) (v : Vector)
  (j : Fin 2048) (rows : RowLaws stock)

/-- Keep the 356000 digit cap and spend the improved omission count
on the *discarded* branch only. -/
theorem discard (ha : ActiveKey s) :
    (𝔼 R, (rowDist rows).real (Set.ofPred (Fine.discarded s t v j R))) ≤ 1/2^73 := by
  apply Coupled.avg_flag _ _ (by positivity)
  intro r
  let p := reference s v j (keyErrors r) t
  have hk : ActiveKey p.s := ha
  have hb := add_le_add (Dense.rare p) (Fine.heavy_bound p hk)
  rw [← Finset.expect_add_distrib] at hb
  exact (Finset.expect_le_expect fun R _ => flag_union id).trans (hb.trans (by norm_num))

theorem cell_bound (ha : ActiveKey s) :
    (𝔼 R, (rowDist rows).real (Set.ofPred (extreme s t v j d R))) ≤
      2*Real.exp (charge s-threshold d) + 1/2^73 := by
  have h := add_le_add (Tilt.retained_bound d s t v j rows ha) (discard s t v j rows ha)
  rw [← Finset.expect_add_distrib] at h
  refine le_trans ?_ h
  apply Finset.expect_le_expect
  intro R _
  refine le_trans ?_ (measureReal_union_le _ _)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  exact fun r hr => or_iff_not_imp_right.mpr fun hd => ⟨hr,hd⟩
end Circuit.Mirror
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
