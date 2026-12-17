import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutLayer

/-! # A square-root bound for the sum over each complete Walsh layer -/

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

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage (bounded)

noncomputable def layerSum (hk : 3 ≤ k) (r : Slots k) (F : System k → Bool) (j : ℕ) :=
  ∑ u ∈ modeLayer k j, cutMode k hk r F u

private theorem layer_average {A I : Type} [Fintype A] (U : Finset I)
    (P : ProbComp A) (F : I → A → ℝ) :
    expectation P (fun x ↦ ∑ i ∈ U, F i x) = ∑ i ∈ U, expectation P (F i) := by
  simp only [expectation, Finset.mul_sum]
  exact Finset.sum_comm

theorem layer_law (hk : 3 ≤ k) (r : Slots k) (F : System k → Bool) (j : ℕ) :
    layerSum k hk r F j =
      expectation ($ᵗ Secret k) (fun t ↦ rowMean k hk r (fun s e C ↦
        layerWeight k j (cutDistance k s t) *
          (outputValue k F (cutSystem k C s e (cutBits k t)) -
            outputValue k F (plainCut k C s e)))) := by
  simp only [layerSum,cutMode,rowMean,← layer_average,← Finset.expect_sum_comm,
    layer_kernel,Finset.sum_mul]

theorem layer_secure (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : 3 ≤ i) (r : Slots i) (F : System i → Bool) (j : ℕ),
        Builds (systemWires i) {F} (J.eval i) →
        |layerSum i hk r F j| ≤ Real.sqrt (modeLayer i j).card * ε i := by
  obtain ⟨ε,hε,h⟩ := hint_moment_secure hl size 1 J
  refine ⟨ε,hε,?_⟩
  filter_upwards [overlap_fits] with i hfit
  intro hk r F j hf
  rw [layer_law]
  apply bounded
  intro t
  let c := Real.sqrt (modeLayer i j).card
  by_cases hz : (modeLayer i j).card = 0
  · simp only [layer_kernel,Finset.card_eq_zero.mp hz,Finset.sum_empty,zero_mul,
      rowMean,Finset.expect_const Finset.univ_nonempty,expectation_const,abs_zero]
    simp
  have hp : 0 < c := by unfold c; positivity
  let β := fun g ↦ c⁻¹ * layerWeight i j g
  have hb : (𝔼 s, (β (cutDistance i s t))^2) ≤ (((1:Polynomial ℕ).eval i : ℕ) : ℝ) := by
    simp only [β,mul_pow,inv_pow,← Finset.mul_expect,layer_second,Polynomial.eval_one,Nat.cast_one]
    rw [show c^2 = ((modeLayer i j).card : ℝ) from Real.sq_sqrt (Nat.cast_nonneg _),
      inv_mul_cancel₀ (by exact_mod_cast hz)]
  have hu := h i hk r (distanceHint i hfit t) (fun _ ↦ cutBits i t) (fun _ ↦ F)
    β (by rw [size_eq]) hb (fun _ ↦ hf)
  simp only [hintGap,rowMean,distanceHint,β,mul_assoc,← Finset.mul_expect,
    expectation_const_mul,abs_mul,abs_inv,abs_of_pos hp] at hu
  apply (inv_mul_le_iff₀ hp).mp
  simp only [rowMean,← Finset.mul_expect,expectation_const_mul]
  exact hu

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
