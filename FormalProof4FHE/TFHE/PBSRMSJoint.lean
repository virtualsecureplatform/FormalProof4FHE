module
public import FormalProof4FHE.TFHE.PBSRMSAny
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.RMS
open Triple.Dormant Circuit.Dyadic
variable (q : Dyadic.Rate) (r : ℕ) {n d : ℕ}
  (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

/-- The shared mask energy exception is paid only once over the whole circuit. -/
theorem joint (hr : r ≤ 222) (h₀ : 55 ≤ d) (hd : d ≤ 256) (os : List Op) (b : ℝ)
    (hb : (stockLaw rows (n+1)).real (Set.ofPred (Signed.interrupted bits t os)) ≤ b) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      1/2^896 + (Precise.initial os.length + b + os.length * total q r 36 d) := by
  have hh := (measureReal_union_le _ _).trans (add_le_add hb (paid_any q r bits rows t d os hr))
  rw [add_assoc (Precise.initial _)]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (Spectral.shared rows (n+1)) ((measureReal_union_le _ _).trans
    (add_le_add (Precise.base_bound rows os) hh))))
  exact fun v hv => or_iff_not_imp_left.mpr fun he => or_iff_not_imp_left.mpr fun hu =>
    or_iff_not_imp_left.mpr fun hp => ⟨he,
      Precise.split_missed bits t h₀ hd os v (Tilt.missed bits t h₀ os v hv) hu hp⟩

/-- Two sufficient graph conditions with the same history bound. -/
def route (n : ℕ) (os : List Op) :=
  Fiber.linked os ∨ (Chronology.graph n os).Nodup ∧ os.length ≤ 960

theorem interrupted (os : List Op) (h : route n os) (hg : os.length ≤ 4933) :
    (stockLaw rows (n+1)).real (Set.ofPred (Signed.interrupted bits t os)) ≤
      os.length * (1/2^57) := by
  rcases h with h|⟨hn,hl⟩
  · exact Pivot.interrupted_bound bits rows t os h hg
  refine (measureReal_mono ?_).trans (Grouped.rank_bound bits rows t os hn hl)
  exact fun v hv hi => hv (Mirror.shifts t _ _ _ _ hi)
end Circuit.RMS
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
