import FormalProof4FHE.LWE.GSWOneCircularOperationalCorrectness
import FormalProof4FHE.LWE.GSWOneCircularDigitSliceSecurity
import FormalProof4FHE.LWE.GSWOneCircularNativeSizeSecurity
import FormalProof4FHE.LWE.GSWOneCircularNativeHoldDelay

/-! # Reusable correctness and the degree of the security bound -/

open Matrix OracleComp Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical

namespace FormalProof4FHE.LWE.GSWOneCircular.Operational

open GSWGadget GSWBootstrap GSWAccumulator GSWPublicKey GSWCircuit GSWSampling
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters

open GSWSampling Security Prediction GSWStoredSecurityView
open Tangent.Clique.Direct.Reorder.Block (cubic)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Small)
open StoredParity.Circuit (Circular)
open DigitSlice (Noises Observers Secure)

/-- One correct key for every circuit, eventually in the security parameter. -/
def Reusable (χ : Noises) : Prop := ∀ᶠ k in atTop, Correct k (χ k)

/-- The observer gets the full stored key. Only the degree of the
polynomial bounding its randomized circuit size is restricted. -/
def Through (χ : Noises) (d : ℕ) : Prop :=
  ∀ (P : Polynomial ℕ) (f : Observers), P.natDegree ≤ d → Small f P → Secure χ f

theorem growth_bound (P : Polynomial ℕ) {d : ℕ} (hp : P.natDegree ≤ d) (k : ℕ) :
    P.eval k ≤ P.eval 1 * (k+1)^d := by
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range (p := P) 1,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [one_pow,mul_one]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ k) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hp)))

theorem native_family (hl : Hard dimension) : Reusable fresh ∧ Through fresh 12 := by
  refine ⟨native_correct,?_⟩
  intro P f hp hf
  exact NativeInterior.polynomial hl P f hf (P.eval 1) (Eventually.of_forall (growth_bound P hp))

theorem cubic_family (hl : Hard cubic) : Reusable fresh ∧ Through fresh 13 := by
  refine ⟨native_correct,?_⟩
  intro P f hp hf
  exact NativeSize.polynomial hl P f hf (P.eval 1) (Eventually.of_forall (growth_bound P hp))

theorem interval_family (hl : Hard dimension) :
    Reusable IntervalCover.noise ∧ Through IntervalCover.noise 14 := by
  refine ⟨interval_correct,?_⟩
  intro P f hp hf
  exact IntervalDepth.polynomial hl P f hf (P.eval 1) (Eventually.of_forall (growth_bound P hp))

theorem all_degrees : (∀ d, Through fresh d) ↔ Circular := by
  constructor
  · exact fun h P f hf ↦ h P.natDegree P f le_rfl hf
  exact fun hc _ P f _ hf ↦ hc P f hf

/-- The unrestricted target for the original sampler still requires the
ordinary LWE challenge to be hidden in the presence of the other hints. -/
theorem full_iff_hint (hl : Hard dimension) : (Reusable fresh ∧ Circular) ↔
    ∀ (P : Polynomial ℕ) (f : Observers), Small f P → ∀ j : NativeHold.Index,
      negligible (fun k ↦ ENNReal.ofReal
        (NativeHold.advantageAt k (j k) (NativeNoisy.test k (f k)))) := by
  rw [← NativeHold.circular_iff_fresh hl]
  exact ⟨And.right,fun h ↦ ⟨native_correct,h⟩⟩

end FormalProof4FHE.LWE.GSWOneCircular.Operational
