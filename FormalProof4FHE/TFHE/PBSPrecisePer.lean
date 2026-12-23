module
public import FormalProof4FHE.TFHE.PBSPreciseFlat
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
variable {n d k m b : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem linked_per (hc : perGate true d k m b)
    (os : List Op) (hl : Fiber.linked os) (hg : os.length ≤ m) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      os.length * (1/2^b) := by
  by_cases hn : os.length = 0
  · rw [List.length_eq_zero_iff.mp hn]
    have he : Set.ofPred (Tilt.failure bits t d []) = ∅ :=
      Set.eq_empty_of_forall_notMem fun v hv => Tilt.missed bits t (of_decide_eq_true hc).1 [] v hv
    rw [he,measureReal_empty]
    positivity
  have he := certified_link bits rows t (to_check hc (by omega) hg) os hl le_rfl
  push_cast at he
  exact he

theorem used (hc : perGate false d k m b)
    (os : List Op) (hg : (Cone.distinct n os).length ≤ m) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      (Cone.distinct n os).length * (1/2^b) := by
  by_cases hn : (Cone.distinct n os).length = 0
  · have h₀ := (of_decide_eq_true hc).1
    refine le_trans (measureReal_mono fun v hv => Tilt.compact bits t h₀ os v hv) ?_
    have he : (fun v => Tilt.failure bits t d (Cone.distinct n os) v) = (∅ : Set (Batch (n+1))) := by
      ext v
      simp [Tilt.failure,hn]
      exact id
    change (stockLaw rows (n+1)).real (fun v => Tilt.failure bits t d (Cone.distinct n os) v) ≤ _
    rw [he,measureReal_empty]
    positivity
  have he := certified bits rows t (to_check hc (by omega) hg) os le_rfl
  push_cast at he
  exact he
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
