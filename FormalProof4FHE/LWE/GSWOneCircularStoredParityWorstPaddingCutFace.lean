import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAddRows

/-! # Binary LWE with a partial assignment on the selected cut rows -/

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

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage
  (keep shift atSecret mean restrict_law bounded)
open Correction.Affine.Rigidity.Public (swap)
local notation "errors" => ProbComp.sampleIID M (narrow k)

def face (I t s : Secret k) := Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.keep k I s = Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.keep k I t

noncomputable def faceGap (hk : 3 ≤ k) (r : Slots k) (I t : Secret k)
    (G : System k → Bool) :=
  rowMean k hk r (fun s e C ↦ if face k I t s then
    outputValue k G (plainCut k C s e) - uniformMean k G else 0)

theorem base_fixed (hk : 3 ≤ k) (r : Slots k) (s : Secret k) (e : Body k)
    (G : System k → ℝ) :
    atSecret k (fun X ↦ G (baseRows k hk r X)) s e =
      𝔼 C, G (plainCut k C s (rowNoise k hk r e)) := by
  rw [atSecret,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    ← selected_uniform k hk r]
  simp only [baseRows,Function.comp_apply,inject_native,plainCut]
  rfl

theorem face_fixed (hk : 3 ≤ k) (r : Slots k) (I t s : Secret k) (e : Body k)
    (G : System k → Bool) :
    (𝔼 C, (if face k I t s then outputValue k G (plainCut k C s (rowNoise k hk r e)) -
      uniformMean k G else 0)) =
      expectation ($ᵗ Pad k) (fun A ↦ (𝔼 C, outputValue k G
        (addRows k (unlabelled k hk r (shift k I t A)) (plainCut k C s (rowNoise k hk r e)))) -
        uniformMean k G) := by
  let D₁ := outputValue k G
  have hu : Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.mean k (fun X ↦ D₁ (baseRows k hk r X)) = uniformMean k G := by
    rw [Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.mean,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
      base_uniform]
    rfl
  have he (A : Pad k) : atSecret k (fun X ↦ D₁ (baseRows k hk r (X + shift k I t A))) s e =
      𝔼 C, D₁ (addRows k (unlabelled k hk r (shift k I t A))
        (plainCut k C s (rowNoise k hk r e))) := by
    simp only [add_base]
    exact base_fixed k hk r s e (fun X ↦ D₁ (addRows k (unlabelled k hk r (shift k I t A)) X))
  have ht := restrict_law k (fun X ↦ D₁ (baseRows k hk r X)) I t s e
  simp only [he,hu,base_fixed] at ht
  rw [SquaredBias.expectation_sub,expectation_const,ht]
  by_cases h : face k I t s
  · simp only [h,ite_true,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
    unfold face at h; rw [ite_eq_left h]
  simp only [h,ite_false,Finset.expect_const Finset.univ_nonempty]
  unfold face at h; rw [ite_eq_right h,sub_self]


theorem face_average (hk : 3 ≤ k) (r : Slots k) (I t : Secret k) (G : System k → Bool) :
    faceGap k hk r I t G =
      expectation ($ᵗ Pad k) (fun A ↦ nativeMean k hk r
        (G ∘ addRows k (unlabelled k hk r (shift k I t A))) - uniformMean k G) := by
  simp only [faceGap,native_rows,rowMean,face_fixed]
  conv_lhs =>
    arg 2
    ext s
    rw [swap]
  rw [swap]
  simp only [SquaredBias.expectation_sub,expectation_const]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
