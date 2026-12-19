module
public import FormalProof4FHE.TFHE.PBSRMSCert
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.RMS
open Triple.Dormant Circuit.Dyadic
variable {q : Dyadic.Rate} {r g d k z n : ℕ}
  (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem per (hc : perGate q r d k z) (os : List Op) (hl : route n os) (hg : os.length ≤ 4933) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      os.length * (1/2^z) := by
  by_cases hn : os.length = 0
  · rw [List.length_eq_zero_iff.mp hn]
    have he : Set.ofPred (Tilt.failure bits t d []) = ∅ :=
      Set.eq_empty_of_forall_notMem fun v hv => Tilt.missed bits t (of_decide_eq_true hc).1 [] v hv
    rw [he,measureReal_empty]
    positivity
  have he := certified bits rows t (to_budget hc (by omega) hg) os hl le_rfl
  push_cast at he
  exact he

theorem used (hc : perGate q r d k z) (os : List Op) (hg : (Cone.distinct n os).length ≤ 960) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      (Cone.distinct n os).length * (1/2^z) :=
  (measureReal_mono fun v hv => Tilt.compact bits t (of_decide_eq_true hc).1 os v hv).trans
    (per bits rows t hc _ (.inr ⟨Chronology.distinct n os,hg⟩) (by omega))
end Circuit.RMS
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
