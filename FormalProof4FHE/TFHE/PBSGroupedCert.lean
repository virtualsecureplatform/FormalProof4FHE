module
public import FormalProof4FHE.TFHE.PBSGroupedRank
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Grouped
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Precise
variable {n d k m : ℕ} {b : ℚ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

/-- The rank bound gives the same reserve as a linked history
for every wiring through 960 distinct requests. -/
theorem certified (hc : Precise.check true d k m b) (hm : m ≤ 960)
    (os : List Op) (hg : (Cone.distinct n os).length ≤ m) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (b:ℝ) := by
  obtain ⟨h₀,hd,_⟩ := of_decide_eq_true hc
  have hb := rank_bound bits rows t _ (Chronology.distinct n os) (hg.trans hm)
  refine le_trans (measureReal_mono fun v hv => Tilt.compact bits t h₀ os v hv)
    ((Precise.joint bits rows t h₀ hd _ ((Cone.distinct n os).length * (1/2^57)) ?_).trans ?_)
  · refine le_trans (measureReal_mono ?_) hb
    exact fun v hv hi => hv (Mirror.shifts t _ _ _ _ hi)
  have he := Precise.numeric hc hg
  simp only [Precise.reserve,ite_true,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_one,
    Rat.cast_natCast,Rat.cast_ofNat] at he
  exact he

theorem used {b : ℕ} (hc : perGate true d k m b) (hm : m ≤ 960)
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
  have he := certified bits rows t (to_check hc (by omega) hg) (hg.trans hm) os le_rfl
  push_cast at he
  exact he
end Circuit.Grouped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
