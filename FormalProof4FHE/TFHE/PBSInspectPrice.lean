module
public import FormalProof4FHE.TFHE.PBSInspectValid
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Inspect
open Double Triple.Dormant
variable {d n : ℕ} (Q : Margin.Quote d)
  (bits : Fin (n+1) → Bool) (t : Twiddles) (rows : RowLaws stock) (os : List Op)
local notation "P" => stockLaw rows (n+1)
local notation "F" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d os))
local notation "D" => Cone.distinct n os
variable {m B : ℕ}

def globalFit (m B : ℕ) :=
  decide (m ≤ 2471) && decide (Estimate.cost Q m ≤ Verifier.charge B)

def localFit (g K e m B : ℕ) (os : List Op) :=
  decide (m * Estimate.tree Q K e ≤ Verifier.charge B) && fits g os

theorem full (hd : 55 ≤ d) (hg : (D).length ≤ m) (h : globalFit Q m B) :
    F ≤ (Verifier.charge B:ℝ) := by
  rw [globalFit,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
  exact (Estimate.distinct Q bits t rows os hd hg h.1).trans (Rat.cast_le.mpr h.2)

theorem part {g k K e a b r : ℕ} (hd : 55 ≤ d) (hg : (D).length ≤ m)
    (hc : Balanced.fits g k K e a b r) (hu : g ≤ 4130) (h : localFit Q g K e m B os) :
    F ≤ (Verifier.charge B:ℝ) := by
  rw [localFit,Bool.and_eq_true,decide_eq_true_eq] at h
  have hq := (Rat.cast_le (K := ℝ)).mpr h.1
  rw [Rat.cast_mul,Rat.cast_natCast] at hq
  exact (Estimate.compact Q bits t rows os hd hc (sound n os h.2) hu).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg)
      (Rat.cast_nonneg.mpr (Estimate.tree_pos Q))).trans hq)

/-- First try the entire graph. For a wide circuit check the largest
unfolded expression, using the least restrictive test within budget. -/
def test (m B : ℕ) (os : List Op) :=
  globalFit Q m B ||
    localFit Q 4130 2066 53 m B os ||
    localFit Q 4100 2051 57 m B os ||
    localFit Q 3674 1838 113 m B os

theorem tested (hd : 55 ≤ d) (hg : (D).length ≤ m) (h : test Q m B os) :
    F ≤ (Verifier.charge B:ℝ) := by
  simp only [test,Bool.or_eq_true] at h
  rcases h with ((h|h)|h)|h
  · exact full Q bits t rows os hd hg h
  · exact part Q bits t rows os hd hg (by decide : Balanced.fits 4130 1872 2066 53 9 2260 90)
      (by decide) h
  · exact part Q bits t rows os hd hg (by decide : Balanced.fits 4100 1858 2051 57 9 2244 90)
      (by decide) h
  exact part Q bits t rows os hd hg (by decide : Balanced.fits 3674 1656 1838 113 8 2020 85)
    (by decide) h
end Circuit.Inspect
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
