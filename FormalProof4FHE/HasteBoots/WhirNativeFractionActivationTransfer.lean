module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionActivationRisk

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionActivationTransfer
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

open WhirNativeFractionActivationRisk (exposure joint measured)
open WhirConcreteV13ClassicalDomain (Raw)
open WhirConcreteV13ClassicalPartition (extract split)
open WhirDynamicSecurity (experiment)

theorem space (fit : n ≤ 2^64) (w : ℕ) :
    exposure n w ≤ (↑(2*w : ℕ) : ENNReal) / 2^128 := by
  have le : (n : ENNReal) ≤ 2^64 := by exact_mod_cast fit
  unfold exposure
  refine (add_le_add (mul_le_mul_of_nonneg_right le bot_le) le_rfl).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofNat,ENNReal.toReal_one,
    Nat.cast_mul,Nat.cast_ofNat]
  norm_num
  linarith only [Nat.cast_nonneg (α := ℝ) w]

variable (fit : n ≤ 2^64) (g : Schedule n) (W : ℕ)

/-- The external tape may be filled arbitrarily at the masked positions.
Requiring an alarm for every filling leaves a predicate of the actual
shared oracle and registered salt vector alone. -/
def fault :=
  {x : Raw n | ∀ v : World, extract fit (x,v) ∈ alarm g (W/2)}

theorem transferred :
    experiment n (fault fit g W) ≤ exposure n (W/2) := by
  have sub : fault fit g W ×ˢ (Set.univ : Set World) ⊆ extract fit ⁻¹' alarm g (W/2) :=
    fun x hx => hx.1 x.2
  have le := (measure_mono sub).trans
    (((split fit).measure_preimage (measured g (W/2)).nullMeasurableSet).le.trans (joint g (W/2)))
  rwa [Measure.prod_prod,measure_univ,mul_one] at le

theorem security : experiment n (fault fit g W) ≤ (W : ENNReal) / 2^128 :=
  (transferred fit g W).trans ((space fit _).trans
    (ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.mul_div_le W 2)) _))

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionActivationTransfer
