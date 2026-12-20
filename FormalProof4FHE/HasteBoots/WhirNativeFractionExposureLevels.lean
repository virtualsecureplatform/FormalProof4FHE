module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionExposureExact

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionExposureLevels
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

open WhirNativeFractionExposureAllocation (price)
open WhirNativeFractionExposureRegistration (slotRate)
variable (W k : ℕ)

open WhirNativeFractionExposureExact (numerator risk rated)

theorem one (single : n ≤ 1) (full : W < 2^128) :
    risk n W ≤ 1 / 2^128 := by
  apply rated
  simp only [numerator]
  omega

theorem two (pair : n ≤ 2) (limited : W ≤ 2^119 + 5) :
    risk n W ≤ 1 / 2^128 := by
  apply rated
  simp only [numerator]
  omega

theorem many (slots : n ≤ 563500246630911) (full : W < 2^128) :
    risk n W ≤ 1 / 2^80 := by
  apply rated
  simp only [numerator]
  omega

theorem any (fit : n ≤ 2^64) (full : W < 2^128) :
    risk n W ≤ 1 / 2^65 := by
  apply rated
  simp only [numerator]
  omega

theorem modest (limited : W ≤ 2^50) :
    risk n W ≤ 1 / 2^80 := by
  apply rated
  simp only [numerator]
  omega

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionExposureLevels
