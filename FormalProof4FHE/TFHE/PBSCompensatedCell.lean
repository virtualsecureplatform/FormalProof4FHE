module
public import FormalProof4FHE.TFHE.PBSCompensatedPremium
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Compensated
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
open Margin (size weight)
open RMS (retained γ threshold level)
open Coupled (attempt pilot_stable)
variable (r : Pair) (n : ℕ) (d : ℕ) (s : Setup stock) (t : Twiddles)
  (v : Vector) (j : Fin 2048) (laws : RowLaws stock)

theorem separation : fee r s - level r.low n s d = weighted r s (γ r.low) - threshold r.low n d := by
  unfold weighted RMS.γ RMS.threshold RMS.level Spectral.residual Spectral.cap
  ring

local notation "S" => pilot s v
local notation "z₀" => center s v j
local notation "W₀" => attempt S t z₀ Words.positive 0

theorem retained_bound (hn : n ≤ 222) (ha : ActiveKey s) :
    (𝔼 R, (rowDist laws).real (Set.ofPred (retained n d s t v j R))) ≤ 2*Real.exp (weighted r s (γ r.low)-threshold r.low n d) := by
  rw [← separation r n d s]
  have hs := pilot_stable s v j
  have hp := tail S t z₀ Words.positive (project r W₀ 1) (tilt r.low) (Measure.dirac 0) laws hs
    (works _ _ _ _ r _ hs ha (by decide)) (level r.low n s d)
  have hm := tail S t z₀ Words.positive (project r W₀ (-1)) (-(tilt r.low)) (Measure.dirac 0) laws hs
    (works _ _ _ _ r _ hs ha (by decide)) (level r.low n s d)
  rw [pay r _ 1 (by decide)] at hp
  rw [pay r _ (-1) (by decide)] at hm
  have same (z : ℤ) :
      Tilt.high S t z₀ Words.positive (Dyadic.project r.low W₀ z) =
      Tilt.high S t z₀ Words.positive (project r W₀ z) := by
    funext a u R x
    simp only [Tilt.high,Tilt.total,scale,Dyadic.scale]
  have point (R : RingTape) := RMS.retained_point r.low n d s t v j laws hn R
  simp only [same] at point
  refine (Finset.expect_le_expect fun R _ => point R).trans ?_
  rw [Finset.expect_add_distrib]
  rw [two_mul]
  exact add_le_add hp hm

theorem cell_bound (hn : n ≤ 222) (ha : ActiveKey s) :
    (𝔼 R, (rowDist laws).real (Set.ofPred (Spectral.extreme s t v j d R))) ≤
      2*Real.exp (weighted r s (γ r.low)-threshold r.low n d) + 1/2^n := by
  have h := add_le_add (retained_bound r n d s t v j laws hn ha) (Dyadic.discard n s t v j laws (by omega) ha)
  rw [← Finset.expect_add_distrib] at h
  refine le_trans ?_ h
  apply Finset.expect_le_expect
  intro R _
  refine le_trans ?_ (measureReal_union_le _ _)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  exact fun r hr => or_iff_not_imp_right.mpr fun hd => ⟨hr,hd⟩
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
