module
public import FormalProof4FHE.TFHE.PBSChronologyCache
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Chronology
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {n d c : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
set_option exponentiation.threshold 1024

theorem joint (h₀ : 42 ≤ d) (hd : d ≤ 256) (hr : Coupled.Rate d c)
    (os : List Op) (hn : (graph n os).Nodup) :
    (stockLaw rows (n+1)).real {v | Radius.missed bits t d v os} ≤
      1/2^44 + 1/2^630 + os.length * (1/2^79) +
        ((2^os.length-1)/2^299 + os.length * (c:ℝ)/2^50) := by
  have hh := (measureReal_union_le _ _).trans (add_le_add
    (rank_bound bits rows t os hn) (Radius.tested_bound bits rows t hr os))
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (Radius.base_bound rows os) hh))
  exact fun v hv => or_iff_not_imp_left.mpr fun hb => or_iff_not_imp_left.mpr fun hp =>
    Radius.split_miss bits t h₀ hd os v hv hb hp

def budget (c g : ℕ) : ℝ := 1/2^44 + 1/2^630 + g * (1/2^79) +
  ((2^g-1)/2^299 + g * (c:ℝ)/2^50)

theorem fixed_circuit (h₀ : 55 ≤ d) (hd : d ≤ 256) (hr : Coupled.Rate d c)
    (os : List Op) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      budget c (Cone.distinct n os).length := by
  refine (measureReal_mono ?_).trans
    (joint bits rows t (by omega) hd hr _ (distinct n os))
  exact fun v h => Tilt.missed bits t h₀ _ v (Tilt.compact bits t h₀ os v h)

/-- A joint numerical bound in units of 2⁻⁷⁹. The rank term is
rounded upward to an integer number of ticks. -/
def amount (c g : ℕ) := 2^35 + 1 + g * (1 + c * 2^29) + 2^(g-220)

theorem ticks (c g : ℕ) : budget c g ≤ (amount c g:ℝ)/2^79 := by
  have hh : (2:ℝ)^g ≤ 2^(g-220)*2^220 := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold amount budget
  push_cast
  linarith only [hh]

theorem rounded (h₀ : 55 ≤ d) (hd : d ≤ 256) (hr : Coupled.Rate d c)
    (os : List Op) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      (amount c (Cone.distinct n os).length:ℝ)/2^79 :=
  (fixed_circuit bits rows t h₀ hd hr os).trans (ticks _ _)
end Circuit.Chronology
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
