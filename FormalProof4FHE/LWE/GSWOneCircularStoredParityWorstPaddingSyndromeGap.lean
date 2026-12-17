import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingSyndromeFamily

/-! # Any intermediate encoding that permits a uniform-looking linear image must retain information -/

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

noncomputable def unitTest (U : MatE) : ℝ := if IsUnit U then 1 else 0

noncomputable def uniformUnits := 𝔼 U : MatE, unitTest k U

theorem units_lower (hk : 1 ≤ k) : 1 ≤ ((E₀:ℝ)+1) * uniformUnits k := by
  refine edge_mass k hk (unitTest k) 1 zero_le_one ?_ ?_
  · intro U
    simp only [unitTest]
    split <;> norm_num
  intro U hu
  simp [unitTest,hu]

variable {Ω Y₁ : Type} [Fintype Ω] [DecidableEq Y₁]

noncomputable def unitGap (P : ProbComp Ω) (U : Ω → (MatE)) :=
  |uniformUnits k - expectation P (unitTest k ∘ U)|

noncomputable def imageCharge (P : ProbComp Ω) (F : Finset (ErrorInput k))
    (f : Ω → ErrorInput k → Y₁) (ρ : ℝ) :=
  expectation P fun t ↦ (F.image (f t)).card * ρ

theorem projection_tradeoff (hk : 1 ≤ k) (b : ℕ)
    (hc : ∀ X : System k, (solutions k X b).card < cap k)
    (F : Finset (ErrorInput k)) (hf : ∀ x ∈ F, ∀ p, (mag (x.2 p)).natAbs ≤ b)
    (μ : ErrorInput k → ℝ) (hμ : ∑ x ∈ F, μ x = 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hm : ∀ x ∈ F, μ x ≤ ρ)
    (P : ProbComp Ω) (A : Ω → (MatA)) (U : Ω → (MatE))
    (f : Ω → ErrorInput k → Y₁) (π : Ω → Y₁ → (NoiseT))
    (hπ : ∀ t, ∀ x ∈ F, π t (f t x) = syndrome k (A t) (U t) x) :
    1 ≤ ((E₀:ℝ)+1) * (unitGap k P U +
      (↑(cap k - 1) : ℝ) * imageCharge k P F f ρ) := by
  have h : expectation P (unitTest k ∘ U) ≤ (↑(cap k - 1) : ℝ) * imageCharge k P F f ρ := by
    rw [imageCharge,← expectation_const_mul]
    apply Span.mono_E
    intro t
    simp only [Function.comp_apply,unitTest]
    split
    · next hu =>
        apply range_charge k b hc (basis k (A t) (U t)) F hf (f t)
          (fun y ↦ (U t)⁻¹ *ᵥ π t y) _ μ hμ ρ hρ hm
        intro x hx
        rw [hπ t x hx,syndrome_eq k (A t) (U t) hu]
    positivity
  refine (units_lower k hk).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (sub_le_iff_le_add.mp (le_abs_self _)).trans (add_le_add le_rfl h)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
