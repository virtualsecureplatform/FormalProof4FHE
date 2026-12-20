module
public import FormalProof4FHE.TFHE.PBSSieveAccounting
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

def phase (p q r : ℕ) : Price :=
  fun l a => Occupancy.phaseDebt t d bits rows l a p q r

def collision (p q r : ℕ) : Price :=
  fun l a => Occupancy.expense t d bits rows l a p q r

def gap (p q r : ℕ) := outstanding (best (phase bits t d rows p q r) n) n os
def cost (p q r : ℕ) := outstanding (best (collision bits t d rows p q r) n) n os

local notation "A" => phase bits t d rows p q r
local notation "B" => collision bits t d rows p q r
local notation "X" => gap bits t d rows os p q r

theorem gap_nonneg : 0 ≤ X :=
  nonnegative os _ (fun l a => best_pos l a _ fun _ _ => Occupancy.phase_pos _ _ _ _ _ _ _ _ _)

theorem gap_le (H : Hybrid.Budget d p q) (hr : r ≤ p) :
    X ≤ (F) os := by
  refine lower bits t d rows os _ ?_ ?_
  · intro l a
    refine (add_le_add le_rfl (min_le_left _ _)).trans ?_
    exact (Occupancy.phase_step t d bits rows l a p q r H hr).1
  exact fun l a => best_pos l a _ fun _ _ => Occupancy.phase_pos _ _ _ _ _ _ _ _ _

theorem reduced (H : Hybrid.Budget d p q) (hp : 50 ≤ p) (hu : d ≤ 69) (hr : r ≤ p) :
    (F) os + number n os * (1/2^40 - 1/2^r) ≤ os.length * (1/2^40) + X := by
  refine ledger bits t d rows os _ H hp hu ?_
  intro l a _
  refine least bits t d rows l a A (by positivity)
    (fun _ _ => Occupancy.phase_pos _ _ _ _ _ _ _ _ _) ?_
  intro l' a'
  rw [add_right_comm]
  exact (Occupancy.phase_step t d bits rows l' a' p q r H hr).2

theorem sufficient (H : Hybrid.Budget d p q) (hp : 50 ≤ p) (hu : d ≤ 69) (hr : r ≤ p)
    (h : X ≤ number n os * (1/2^40 - 1/2^r)) :
    (F) os ≤ os.length * (1/2^40) :=
  le_of_add_le_add_right ((reduced bits t d rows os H hp hu hr).trans (add_le_add le_rfl h))

theorem free (H : Hybrid.Budget d p q) (hp : 50 ≤ p) (hu : d ≤ 69) (h : number n os = 0) :
    (F) os ≤ os.length * (1/2^40) := by
  refine sufficient bits t d rows os H hp hu (le_rfl : p ≤ p) ?_
  rw [gap,empty _ _ h,h,Nat.cast_zero,zero_mul]

theorem compare (hd : 42 ≤ d) : X ≤ cost bits t d rows os p q r :=
  monotone os _ fun l a => best_mono l a A
    (fun _ _ => Occupancy.phase_expense _ _ _ _ _ _ _ _ _ hd)
end Circuit.Sieve
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
