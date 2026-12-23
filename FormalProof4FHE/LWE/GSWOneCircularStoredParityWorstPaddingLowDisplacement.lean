import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingLowFamily

/-! # A sufficient one-bit test lower bound for fresh circular security -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Disclosure.Selective.Counts (radixSize upWord up_product upMask reducedSignal up_norm
  radix_factor downWord down_up_low digitWeight digit_small up_gates)
open TFHE.NoiseBounds
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "B" => GSWOneCircular.weight k
local notation "w" => (width k - cutoff k)
local notation "lo" => Fin (GSWOneCircular.weight k)
local notation "low" => Fin (publicSamples k) → Fin (dimension k) → Fin (GSWOneCircular.weight k)
local notation "hi" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "auxB" => BatchTranscript Z N M


local notation "T" => ZMod (radixSize k * radixSize k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coef" => digitWeight k ∘ GSWMixedStoredView.weight (native k) N r₀
local notation "kind" => shape (native k) N r₀

local notation "Square" => Matrix (Fin N) (Fin N) T
local notation "VectorT" => Fin N → T
local notation "NoiseT" => Edge k → T

local notation "MatE" => Matrix (Edge k) (Edge k) T
local notation "MatA" => Matrix (Edge k) (Fin N) T
local notation "E₀" => Fintype.card (Edge k)

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled eventually_small)

def separatesAt (F : System k → Bool) (j : Edge k) (b : ℕ) (C : Coefficients k) :=
  ∀ (s : Secret k) (e : NoiseT), (∀ i, (mag (e i)).natAbs ≤ b) →
    F (equations k C s e) = true ∧ F (displace k j (equations k C s e)) = false

noncomputable def displacementRisk (F : System k → Bool) (j : Edge k) (b : ℕ) :=
  𝔼 C : Coefficients k, if separatesAt k F j b C then (0:ℝ) else 1

theorem displacement_bound (hk : 1 ≤ k) (F : System k → Bool) (p : Picks k)
    (j : Edge k) (b : ℕ) : displacementRisk k F j b ≤ recognitionRisk k F p b := by
  unfold recognitionRisk
  rw [← restrict_uniform k p]
  apply Finset.expect_le_expect
  intro C _
  by_cases h : recognizes k F p b (restrictMasks k p C)
  · have ht : separatesAt k F j b C := fun s e he ↦ displaced k hk F p b C h s e he j
    rw [ite_eq_left h,ite_eq_left ht]
  rw [ite_eq_right h]
  split <;> norm_num

theorem circular_of_displacement (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ Q P : Polynomial ℕ, ∀ᶠ i in atTop, ∀ F : System i → Bool,
      Builds (systemWires i) {F} (J.eval i) →
        ∃ j : Edge i, 1 ≤ ((P.eval i : ℕ) : ℝ) * displacementRisk i F j (Q.eval i)) :
    Circular := by
  by_contra hn
  obtain ⟨J,ε,hε,hh⟩ := recognition_of_failure hl hn
  obtain ⟨Q,P,hP⟩ := h J
  have ht := eventually_small (scaled P hε)
  obtain ⟨i,⟨F,p,hF,hr⟩,hs,he,hk⟩ :=
    ((hh Q).and_eventually (hP.and (ht.and (eventually_ge_atTop 1)))).exists
  obtain ⟨j,hj⟩ := hs F hF
  exact he.not_ge (hj.trans (mul_le_mul_of_nonneg_left
    ((displacement_bound i hk F p j _).trans hr) (Nat.cast_nonneg _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
