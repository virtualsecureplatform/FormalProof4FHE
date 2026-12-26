module
public import FormalProof4FHE.TFHE.PBSSlopeGeneral
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
set_option maxRecDepth 8000
variable {q : Dyadic.Rate} {r g d k z n : ℕ}
  (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem per (hc : RMS.perGate q r d k z) (os : List Op) (hl : (Chronology.graph n os).Nodup) (hg : os.length ≤ 1356) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      os.length * (1/2^z) := by
  by_cases hn : os.length = 0
  · rw [List.length_eq_zero_iff.mp hn]
    have he : Set.ofPred (Tilt.failure bits t d []) = ∅ :=
      Set.eq_empty_of_forall_notMem fun v hv => Tilt.missed bits t (of_decide_eq_true hc).1 [] v hv
    rw [he,measureReal_empty]
    positivity
  have he := certified bits rows t (RMS.to_budget hc (by omega) (hg.trans (by decide))) os hl hg le_rfl
  push_cast at he
  exact he


theorem used76 (os : List Op) (hg : (Cone.distinct n os).length ≤ 1356) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 76 os)) ≤
      (Cone.distinct n os).length * (1/2^41) :=
  (measureReal_mono fun v hv => Tilt.compact bits t (by decide) os v hv).trans
    (per bits rows t (q := RMS.use76) (r := 59) (k := 51) (by decide +kernel)
      _ (Chronology.distinct n os) hg)

theorem all76 (os : List Op) (hg : os.length ≤ 1356) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 76 os)) ≤
      os.length * (1/2^41) :=
  (used76 bits rows t os ((Chronology.size n os).trans hg)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Chronology.size n os)) (by positivity))
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
