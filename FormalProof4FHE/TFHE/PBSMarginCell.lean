module
public import FormalProof4FHE.TFHE.PBSMarginPremium
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Margin
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
open RMS (retained retained_point γ threshold level)
open Coupled (attempt pilot_stable)
variable (r : Rate) (n : ℕ) (d : ℕ) (s : Setup stock) (t : Twiddles)
  (v : Vector) (j : Fin 2048) (laws : RowLaws stock)

theorem separation : fee r s - level r n s d = weighted r s (γ r) - threshold r n d := by
  unfold weighted RMS.γ RMS.threshold RMS.level Spectral.residual Spectral.cap
  ring

local notation "S" => pilot s v
local notation "z₀" => center s v j
local notation "W₀" => attempt S t z₀ Words.positive 0

theorem retained_bound (hn : n ≤ 222) (ha : ActiveKey s) :
    (𝔼 R, (rowDist laws).real (Set.ofPred (retained n d s t v j R))) ≤ 2*Real.exp (weighted r s (γ r)-threshold r n d) := by
  rw [← separation r n d s]
  have hs := pilot_stable s v j
  have hp := Tilt.tail S t z₀ Words.positive (project r W₀ 1) (tilt r) (Measure.dirac 0) laws hs
    (works r _ _ _ _ _ hs ha (by decide)) (level r n s d)
  have hm := Tilt.tail S t z₀ Words.positive (project r W₀ (-1)) (-(tilt r)) (Measure.dirac 0) laws hs
    (works r _ _ _ _ _ hs ha (by decide)) (level r n s d)
  rw [pay r _ 1 (by decide)] at hp
  rw [pay r _ (-1) (by decide)] at hm
  refine (Finset.expect_le_expect fun R _ => retained_point r n d s t v j laws hn R).trans ?_
  rw [Finset.expect_add_distrib]
  rw [two_mul]
  exact add_le_add hp hm

theorem cell_bound (hn : n ≤ 222) (ha : ActiveKey s) :
    (𝔼 R, (rowDist laws).real (Set.ofPred (Spectral.extreme s t v j d R))) ≤
      2*Real.exp (weighted r s (γ r)-threshold r n d) + 1/2^n := by
  have h := add_le_add (retained_bound r n d s t v j laws hn ha) (Dyadic.discard n s t v j laws (by omega) ha)
  rw [← Finset.expect_add_distrib] at h
  refine le_trans ?_ h
  apply Finset.expect_le_expect
  intro R _
  refine le_trans ?_ (measureReal_union_le _ _)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  exact fun r hr => or_iff_not_imp_right.mpr fun hd => ⟨hr,hd⟩
end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
