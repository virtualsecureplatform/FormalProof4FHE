module
public import FormalProof4FHE.TFHE.PBSCrossRank
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cross
open Double Triple.Dormant Fiber Slide

set_option exponentiation.threshold 4096
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

open Circuit.Radius (missed outputFailure)
open Coupled (rate55)

theorem joint (os : List Op) (h : rankCost n os < 4096) :
    (stockLaw rows (n+1)).real {v | missed bits t 55 v os} ≤
      1/2^44 + 1/2^630 + os.length * (1/2^79) + ((rankCost n os:ℝ) + os.length * 84)/2^50 := by
  have hh := (measureReal_union_le _ _).trans (add_le_add
    (Cross.rank_bound bits rows t os h) (Radius.tested_bound bits rows t rate55 os))
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (Radius.base_bound rows os) hh).trans ?_))
  · exact fun v hv => or_iff_not_imp_left.mpr fun hb => or_iff_not_imp_left.mpr fun hp =>
      Radius.split_miss bits t (by decide) (by decide) os v hv hb hp
  rw [Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem single (os : List Op) (h : rankCost n os + 84*os.length ≤ 959) :
    (stockLaw rows (n+1)).real (Set.ofPred (outputFailure bits t os)) ≤ 1/2^40 := by
  have hl : ((rankCost n os:ℝ) + 84 * (os.length:ℝ)) ≤ 959 := by exact_mod_cast h
  refine (measureReal_mono fun v hv => Radius.output_missed bits t _ v hv).trans
    ((Cross.joint bits rows t os (by omega)).trans ?_)
  linarith [Nat.cast_nonneg (α := ℝ) (rankCost n os)]

theorem local55 (os : List Op) (o : Op) (h : score n os o ≤ 875) :
    (stockLaw rows (n+1)).real (Set.ofPred (Coupled.fault 55 bits t os o)) ≤ 1/2^40 :=
  Route.local55 bits rows t (score_sound rate55) os o h

theorem output55 (os : List Op) (h : Route.accepts (score n) 875 os) :
    (stockLaw rows (n+1)).real (Set.ofPred (outputFailure bits t os)) ≤ os.length * (1/2^40) :=
  (measureReal_mono fun v hv => Radius.output_missed bits t _ v hv).trans
    (Route.used55 bits rows t (score_sound rate55) os h)

theorem arbitrary55 (os : List Op) :
    (stockLaw rows (n+1)).real {v | missed bits t 55 v os} ≤
      Route.price (score n) 84 os +
        (stockLaw rows (n+1)).real (Set.ofPred (Route.residual bits t (score n) 55 os)) :=
  Route.arbitrary bits rows t (score n) (by decide) (by decide) rate55 (score_sound rate55) os

end Circuit.Cross
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
