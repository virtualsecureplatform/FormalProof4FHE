module
public import FormalProof4FHE.TFHE.PBSFanInProfile
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.FanIn
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Hybrid (Registers Bits)
variable (t : Twiddles) (d : ℕ) {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (tail : List Op)
open Chronology (graph)
local notation "G" => List.toFinset (graph n os)
local notation "D" => Cone.distinct n os
local notation "F" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d os))
variable {g e b r m p q : ℕ}


theorem price_rank (h : (graph n os).Nodup)
    (hp : Padded.budget G ((G).card * (1/2^e))) :
    (stockLaw rows (n+1)).real (Set.ofPred (Fiber.broke bits t os)) ≤ os.length * (1/2^e) := by
  have he : (G).card = os.length := by
    rw [List.toFinset_card_of_nodup h,Chronology.graph_length]
  rw [he] at hp
  exact Padded.rank t bits rows os h (by positivity) hp

theorem order (n : ℕ) : orderedEdges (graph n os).toFinset :=
  fun p hp => (Chronology.graph_ok n os p (List.mem_toFinset.mp hp)).1

theorem adjustable (h : (graph n os).Nodup) (hc : fits g e m) (hg : os.length ≤ g) :
    (stockLaw rows (n+1)).real (Set.ofPred (Fiber.broke bits t os)) ≤ os.length * (1/2^e) :=
  price_rank t bits rows os h (supply hc G (order os n)
    (((List.toFinset_card_le _).trans (Chronology.graph_length n os).le).trans hg))

theorem orderly (h : (graph n os).Nodup) (hr : regular G b) (H : Rule b r e m) :
    (stockLaw rows (n+1)).real (Set.ofPred (Fiber.broke bits t os)) ≤ os.length * (1/2^e) :=
  price_rank t bits rows os h (ordered_price G (order os n) hr H)

theorem controlled (h : (graph n os).Nodup) (hr : regular G b) (H : Rule b r e m)
    (hq : Hybrid.Budget d p q) : F ≤ os.length * (1/2^e + 1/2^p) :=
  Forward.joint t d bits rows _ hq (orderly t bits rows os h hr H)

theorem certificate (H : Hybrid.Budget d p q) (hc : fits g e m) (hg : (D).length ≤ g) :
    F ≤ (D).length * (1/2^e + 1/2^p) := by
  refine (measureReal_mono (Profile.compact bits t H.low os)).trans ?_
  exact Forward.joint t d bits rows _ H (adjustable t bits rows _ (Chronology.distinct n os) hc hg)

theorem per {u : ℕ} (H : Hybrid.Budget d p q) (hc : fits g e m) (hg : (D).length ≤ g)
    (hu : 1/2^e+(1:ℚ)/2^p ≤ 1/2^u) : F ≤ (D).length * (1/2^u) := by
  have hx := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at hx
  exact (certificate t d bits rows os H hc hg).trans
    (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))

theorem together {u : ℕ} (H : Hybrid.Budget d p q) (hc : fits g e m) (hg : (D).length ≤ g)
    (hu : (g:ℚ)*(1/2^e+1/2^p) ≤ 1/2^u) : F ≤ 1/2^u := by
  have hx := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at hx
  exact (certificate t d bits rows os H hc hg).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg) (by positivity)).trans hx)
end Circuit.FanIn
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
