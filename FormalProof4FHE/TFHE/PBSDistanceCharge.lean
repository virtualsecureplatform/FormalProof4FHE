module
public import FormalProof4FHE.TFHE.PBSDistanceRates
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Distance
open Double Triple.Dormant Transcript
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles)
variable (b m h : ℕ) (os : List Op)
open Sparse (issued risk small later earlier)
set_option exponentiation.threshold 18000

local notation "G" => List.length os
local notation "B" => cutoff G
local notation "P" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t 72 os))

theorem on_list (hl : Fiber.linked os) (hn : G ≤ 2^40) :
    risk rows bits t os B ≤ G * (1/2^190 + 1/2^44) := by
  refine Sparse.flex rows bits t _ 2602 44 os hl ?_ (by decide)
  intro j
  have h := count j (by simpa)
  rw [show cutoff os.reverse.length = B by simp] at h
  exact h

theorem allowance (g : ℕ) :
    g * (1/(2:ℝ)^42) + g * (1/2^190 + 1/2^44) +
      630*(4096^g*Logged.tolerance g 41) ≤ g * (1/2^41) := by
  rw [Logged.tolerance]
  field_simp
  norm_num
  linarith [Nat.cast_nonneg (α := ℝ) g]

theorem transfer (hl : Fiber.linked os) (hn : G ≤ 2^40) :
    P ≤ Sparse.heavy rows bits t B os + G * (1/2^41) := by
  have ha := Logged.arbitrary t 72 bits rows Hybrid.budget72 os
    (δ := Logged.tolerance G 41) (by unfold Logged.tolerance;positivity)
  refine ha.trans ?_
  have hp := (Sparse.restrict rows bits t B 72 os).trans
    (add_le_add (on_list rows bits t os hl hn) le_rfl)
  linarith only [hp,allowance G]

def fits := Sparse.heavy rows bits t B os ≤ G * (1/2^41)

theorem stock72 (hl : Fiber.linked os) (hn : G ≤ 2^40) (ha : fits rows bits t os) :
    P ≤ G * (1/2^40) := by
  refine (transfer rows bits t os hl hn).trans ((add_le_add ha le_rfl).trans_eq ?_)
  ring
end Circuit.Distance
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
