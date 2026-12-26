module
public import FormalProof4FHE.TFHE.PBSSieveLinked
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

theorem expense (H : Hybrid.Budget d p q) (hr : r ≤ p) :
    upper bits t d rows (collision bits t d rows p q r) (1/2^r) := by
  intro l a
  refine (Occupancy.phase_step t d bits rows l a p q r H hr).2.trans ?_
  rw [add_right_comm]
  exact add_le_add le_rfl (Occupancy.phase_expense _ _ _ _ _ _ _ _ _ H.low)

theorem linked_bound (H : Hybrid.Budget d p q) (hp : 62 ≤ p) (hl : Fiber.linked os) :
    (F) os ≤ 4508/2^40 + (os.length-5176 : ℕ) * (1/2^41) +
      later 5176 (collision bits t d rows p q 41) os :=
  surplus bits t d rows os _ H hp hl (expense bits t d rows H (by omega : 41 ≤ p))

theorem reserve {m : ℕ} (hm : 5176 ≤ m) {s : ℝ}
    (hs : s ≤ ((m-5176:ℕ)+1336:ℕ) * (1/2^41)) :
    4508/2^40 + (m-5176:ℕ) * (1/2^41) + s ≤ m * (1/2^40) := by
  push_cast [Nat.cast_sub hm] at hs ⊢
  linarith only [hs]

theorem certify_linked (H : Hybrid.Budget d p q) (hp : 62 ≤ p) (hu : d ≤ 69)
    (hl : Fiber.linked os)
    (hs : later 5176 (collision bits t d rows p q 41) os ≤
      ((os.length-5176:ℕ)+1336:ℕ) * (1/2^41)) : (F) os ≤ os.length * (1/2^40) := by
  rcases le_total os.length 5176 with hh|hh
  · exact reset bits t d rows os H.low hu (linked _ hl hh)
  exact (linked_bound bits t d rows os H hp hl).trans (reserve hh hs)

theorem self (b : Fin 1 → Bool) (l : ℕ)
    (hs : later 5176 (collision b t 42 rows 190 193 41) (chain l) ≤
      ((l-5176:ℕ)+1336:ℕ) * (1/2^41)) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 42 (chain l))) ≤ l * (1/2^40) := by
  have he : (chain l).length = l := List.length_replicate
  have hh := certify_linked b t 42 rows _ Hybrid.budget42 (by decide) (by decide)
    (Fiber.self_linked l) (by rw [he];exact hs)
  rw [he] at hh
  exact hh
end Circuit.Sieve
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
