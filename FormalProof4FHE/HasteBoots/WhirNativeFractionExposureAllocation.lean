module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionExposureSlot

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionExposureAllocation
open InputIndexedOracle MeasureTheory
open WhirMultiRead (Tape)
open WhirMultiObserve (Seen branch)
open WhirDynamicScript (Salt Slot Bank Reply coins banks dist)
open WhirDynamicGame (Realization)
open WhirDynamicFiber (iid)
open WhirPooledAverage (mean)
open scoped Classical
noncomputable section

variable {n : ℕ}

open WhirNativeFractionActivationGame (Schedule Outcome Hazard View assess scan alert alarm)
variable (u : World) (z : Realization n) (i : Fin n)

open WhirNativeFractionExposureProbes (probes measured)
open WhirNativeFractionExposureFirst (within)
open WhirNativeFractionActivationVisible (visible)
open WhirNativeFractionActivationSlot (countVisible)
variable (g : Schedule n) (w : ℕ) (r : ENNReal)
local notation "D" => iid dist n
local notation "Fees" => (fun j z => Outcome.count (scan u z j g w))
local notation "Tests" => (fun j z => probes u z j g w)

/-- The most expensive allocation uses the largest possible number
of first activations and spends the remaining tickets on probes. -/
def price (n w : ℕ) (r : ENNReal) : ENNReal :=
  ((w - min n w : ℕ) : ENNReal) * (1 / 2^256) + ((min n w : ℕ) : ENNReal) * r

theorem allocated (lo : 1 / 2^256 ≤ r) (a b : ℕ) (le : a+b ≤ w) (small : b ≤ n) :
    (a : ENNReal) * (1 / 2^256) + (b : ENNReal) * r ≤ price n w r := by
  let m := min n w
  have room : a ≤ w-m + (m-b) := by unfold m; omega
  have full : m-b + b = m := by unfold m; omega
  refine (add_le_add (mul_le_mul' (Nat.cast_le.mpr room) le_rfl) le_rfl).trans ?_
  rw [Nat.cast_add,add_mul,add_assoc]
  refine (add_le_add le_rfl (add_le_add (mul_le_mul' le_rfl lo) le_rfl)).trans ?_
  rw [← add_mul,← Nat.cast_add,full]
  exact le_rfl

theorem feasible (lo : 1 / 2^256 ≤ r) :
    (∑ j, ((Tests j z : ENNReal) * (1 / 2^256) + (Fees j z : ENNReal) * r)) ≤
      price n w r := by
  obtain ⟨joint,slots⟩ := WhirNativeFractionExposureSum.capacity u z g w
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,← Nat.cast_sum]
  exact allocated w r lo _ _ joint slots

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionExposureAllocation
