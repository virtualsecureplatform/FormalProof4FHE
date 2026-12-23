module
public import FormalProof4FHE.TFHE.PBSHybridBounds
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Hybrid
open Triple.Dormant
open Merge (Frame)
open Response (attach)
open Shared.Circuit (push)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
local notation "ν" => inputLaw rows (n+1)
local notation "μ" => Merge.keys rows
variable {p q : ℕ}
local notation "P" => stockLaw rows (n+1)
variable (os : List Op)
local notation "F" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d os))
local notation "C" => shared t d bits rows os

theorem short (H : Budget d p q) (hu : d ≤ 79) (hg : (Cone.distinct n os).length ≤ 1356) :
    C ≤ (Cone.distinct n os).length * (1/2^50) :=
  (interval t d bits rows os H).1.trans
    ((measureReal_mono (Margin.shrink bits t H.low hu os)).trans
      (Compensated.used79 bits rows t os hg))

theorem linked (H : Budget d p q) (hu : d ≤ 76) (hl : Fiber.linked os)
    (hg : os.length ≤ 5117) : C ≤ 1/2^40 :=
  (interval t d bits rows os H).1.trans
    ((measureReal_mono (Margin.shrink bits t H.low hu os)).trans
      (Compensated.joint_link76 bits rows t os hl hg))

theorem cones (H : Budget d p q) (hu : d ≤ 86) (hg : Slope.fits n os) :
    C ≤ os.length * (1/2^40) :=
  necessary t d bits rows os H
    ((measureReal_mono (Margin.shrink bits t H.low hu os)).trans
      (Compensated.each bits rows t os hg))

def pending (n : ℕ) (ps : List Op) :=
  Chronology.bounded n ps ∧ (Chronology.graph n ps).Nodup ∧
  1356 < ps.length ∧ ps.length < 2^40 ∧
  ¬Slope.fits n ps ∧ ¬(Fiber.linked ps ∧ ps.length ≤ 5176)

theorem settled (hd : 42 ≤ d) (hu : d ≤ 84) (hb : Chronology.bounded n os)
    (hn : (Chronology.graph n os).Nodup) (h : ¬pending n os) : F ≤ os.length * (1/2^40) := by
  by_cases ha : os.length ≤ 1356
  · exact (measureReal_mono (Margin.shrink bits t hd (by omega : d ≤ 86) os)).trans
      ((Compensated.used86 bits rows t os ((Chronology.size n os).trans ha)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Chronology.size _ _)) (by positivity)))
  by_cases hg : 2^40 ≤ os.length
  · refine (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans ?_
    rw [probReal_univ,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hg
  by_cases hc : Slope.fits n os
  · exact (measureReal_mono (Margin.shrink bits t hd (by omega : d ≤ 86) os)).trans
      (Compensated.each bits rows t os hc)
  have hl := not_not.mp fun he => h ⟨hb,hn,lt_of_not_ge ha,lt_of_not_ge hg,hc,he⟩
  exact (measureReal_mono (Margin.shrink bits t hd hu os)).trans
    (Compensated.linked84 bits rows t os hl.1 hl.2)
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
