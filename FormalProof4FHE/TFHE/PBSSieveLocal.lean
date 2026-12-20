module
public import FormalProof4FHE.TFHE.PBSSieveInterval
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sieve
open Double Triple.Dormant
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock) (os : List Op) (o : Op)
variable {p q r : ℕ}
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
local notation "D" => Cone.distinct n os
local notation "U" => fun l => (List.length l:ℝ) * (1/2^40)

local notation "X" => gap bits t d rows os p q r
local notation "Y" => cost bits t d rows os p q 41

theorem small_gap (H : Hybrid.Budget d p q) (hp : 50 ≤ p) (hu : d ≤ 69)
    (h : Y ≤ number n os * (1/2^41)) :
    (F) os ≤ os.length * (1/2^40) := by
  refine sufficient bits t d rows os H hp hu (by omega : 41 ≤ p) ?_
  rw [show (1:ℝ)/2^40 - 1/2^41 = 1/2^41 by norm_num]
  exact (compare bits t d rows os H.low).trans h

def moderate (p q : ℕ) :=
  Occupancy.score t d bits rows os o Occupancy.rotation ≤ Occupancy.allowance os o p q

theorem price (h : moderate bits t d rows os o p q) :
    collision bits t d rows p q 41 os o ≤ 1/2^41 := by
  have hp := Occupancy.scale_pos os o p q 41
  unfold collision Occupancy.expense
  rw [div_le_iff₀ (by positivity),mul_comm (1 / _)]
  exact h

def estimates (p q : ℕ) :=
  ∀ l a, openGate n (a::l) → moderate bits t d rows l a p q

theorem by_gate (H : Hybrid.Budget d p q) (hp : 50 ≤ p) (hu : d ≤ 69)
    (h : estimates bits t d rows p q) : (F) os ≤ os.length * (1/2^40) := by
  refine small_gap bits t d rows os H hp hu (each os _ ?_)
  exact fun l a ha => (min_le_left _ _).trans (price bits t d rows l a (h l a ha))

theorem by_gate_all (H : Hybrid.Budget d p q) (hp : 50 ≤ p) (hu : d ≤ 69)
    (h : estimates bits t d rows p q) : Hybrid.goal t d bits rows :=
  fun l => (measureReal_mono (Profile.compact bits t H.low l)).trans
    (by_gate bits t d rows _ H hp hu h)

theorem absent (H : Hybrid.Budget d p q) (hp : 50 ≤ p) (hu : d ≤ 69)
    (h : number n D = 0) : (F) os ≤ (D).length * (1/2^40) :=
  (measureReal_mono (Profile.compact bits t H.low os)).trans (free bits t d rows _ H hp hu h)
end Circuit.Sieve
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
