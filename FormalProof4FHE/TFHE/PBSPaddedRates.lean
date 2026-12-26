module
public import FormalProof4FHE.TFHE.PBSPaddedEstimate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Padded
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Hybrid (Registers Bits)
variable (t : Twiddles) (d : ℕ) {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (tail : List Op)
open Chronology (graph)
local notation "G" => List.toFinset (graph n os)
local notation "D" => Cone.distinct n os
local notation "F" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d os))
variable {g e a m p q : ℕ}

theorem adjustable (h : (graph n os).Nodup) (hc : fits g e a m) (hg : os.length ≤ g) :
    (stockLaw rows (n+1)).real (Set.ofPred (Fiber.broke bits t os)) ≤
      os.length * (1/2^e) := by
  have he : (G).card = os.length := by
    rw [List.toFinset_card_of_nodup h,Chronology.graph_length]
  have hp : budget G ((G).card * (1/2^e)) := price G hc (fun p hp =>
    (Chronology.graph_ok n os p (List.mem_toFinset.mp hp)).1) (he.trans_le hg)
  rw [he] at hp
  exact rank t bits rows os h (by positivity) hp

theorem certificate (H : Hybrid.Budget d p q) (hc : fits g e a m) (hg : (D).length ≤ g) :
    F ≤ (D).length * (1/2^e + 1/2^p) := by
  refine (measureReal_mono (Profile.compact bits t H.low os)).trans ?_
  exact Forward.joint t d bits rows _ H (adjustable t bits rows _ (Chronology.distinct n os) hc hg)

theorem per {u : ℕ} (H : Hybrid.Budget d p q) (hc : fits g e a m) (hg : (D).length ≤ g)
    (hu : 1/2^e+(1:ℚ)/2^p ≤ 1/2^u) : F ≤ (D).length * (1/2^u) := by
  have hx := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at hx
  exact (certificate t d bits rows os H hc hg).trans
    (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))

theorem together {u : ℕ} (H : Hybrid.Budget d p q) (hc : fits g e a m) (hg : (D).length ≤ g)
    (hu : (g:ℚ)*(1/2^e+1/2^p) ≤ 1/2^u) : F ≤ 1/2^u := by
  have hx := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at hx
  exact (certificate t d bits rows os H hc hg).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg) (by positivity)).trans hx)

theorem per72 (hg : (D).length ≤ 1404) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤
      (D).length * (1/2^40) :=
  per t 72 bits rows os Hybrid.budget72 (by decide : fits 1404 41 0 9) hg (by decide +kernel)

theorem joint55 (hg : (D).length ≤ 1385) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 55 os)) ≤ 1/2^40 :=
  together t 55 bits rows os Hybrid.budget55 (by decide : fits 1385 52 0 9) hg (by decide +kernel)
end Circuit.Padded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
