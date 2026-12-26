module
public import FormalProof4FHE.TFHE.PBSSlopeRank
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open RMS (withinBudget perGate)
variable {q : Dyadic.Rate} {r g d k m n : ℕ} {b : ℚ}
  (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem interruption (os : List Op) (h : (Chronology.graph n os).Nodup)
    (hg : os.length ≤ 1356) :
    (stockLaw rows (n+1)).real (Set.ofPred (Signed.interrupted bits t os)) ≤
      os.length * (1/2^57) := by
  refine (measureReal_mono ?_).trans (rank_bound bits rows t os h hg)
  exact fun v hv hi => hv (Mirror.shifts t _ _ _ _ hi)

theorem certified (hc : withinBudget q r d k m b) (os : List Op)
    (hl : (Chronology.graph n os).Nodup) (hu : os.length ≤ 1356) (hg : os.length ≤ m) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (b:ℝ) := by
  obtain ⟨h₀,hd,hr,_⟩ := of_decide_eq_true hc
  refine (RMS.joint q r bits rows t hr h₀ hd os _
    (interruption bits rows t os hl hu)).trans ?_
  have he := RMS.numeric hc hg
  simp only [Precise.reserve,ite_true,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,
    Rat.cast_one,Rat.cast_natCast,Rat.cast_ofNat] at he
  exact he

theorem grouped (hc : withinBudget q r d k m b) (os : List Op)
    (hl : (Cone.distinct n os).length ≤ 1356) (hg : (Cone.distinct n os).length ≤ m) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (b:ℝ) := by
  have h₀ := (of_decide_eq_true hc).1
  refine (measureReal_mono ?_).trans (certified bits rows t hc _ (Chronology.distinct n os) hl hg)
  exact fun v hv => Tilt.compact bits t h₀ os v hv
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
