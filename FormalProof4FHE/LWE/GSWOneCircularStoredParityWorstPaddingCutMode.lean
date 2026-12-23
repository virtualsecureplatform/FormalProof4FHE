import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutWave

/-! # The complete acceptance gap as a sum of uniformly secure modes -/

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
open Correction.Affine.Rigidity.Public (swap)

noncomputable def cutMode (hk : 3 ≤ k) (r : Slots k) (F : System k → Bool) (u : Secret k) :=
  expectation ($ᵗ Secret k) (fun t ↦ rowMean k hk r (fun s e C ↦
    cutWave k s u * cutWave k t u * (outputValue k F (cutSystem k C s e (cutBits k t)) -
      outputValue k F (plainCut k C s e))))

theorem cut_mode_secure (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : 3 ≤ i) (r : Slots i) (F : System i → Bool) (u : Secret i),
        Builds (systemWires i) {F} (J.eval i) → |cutMode i hk r F u| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := hint_secure hl size J
  refine ⟨ε,hε,?_⟩
  filter_upwards [overlap_fits] with i hfit
  intro hk r F u hf
  apply bounded
  intro t
  exact h i hk r (overlapHint i hfit u) (fun _ ↦ cutBits i t) (fun _ ↦ F)
    (fun g ↦ (-1:ℝ)^g.val * cutWave i t u) (by rw [size_eq])
    (fun g ↦ by simp [abs_mul,abs_pow,wave_abs]) (fun _ ↦ hf)

theorem row_interchange (hk : 3 ≤ k) (r : Slots k)
    (G : Secret k → Secret k → (NoiseT) → Coefficients k → ℝ) :
    expectation ($ᵗ Secret k) (fun t ↦ rowMean k hk r (G t)) =
      rowMean k hk r (fun s e C ↦ 𝔼 t, G t s e C) := by
  unfold rowMean
  rw [swap]
  conv_lhs =>
    arg 2
    ext s
    rw [swap]
    arg 2
    ext e
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
      Finset.expect_comm]

theorem cut_mode_sum (hk : 3 ≤ k) (r : Slots k) (F : System k → Bool) :
    (∑ u, cutMode k hk r F u) = bothMean k hk r F - nativeMean k hk r F := by
  have he (u : Secret k) : cutMode k hk r F u =
      rowMean k hk r (fun s e C ↦ 𝔼 t,
        cutWave k s u * cutWave k t u * (outputValue k F (cutSystem k C s e (cutBits k t)) -
          outputValue k F (plainCut k C s e))) :=
    row_interchange k hk r (fun t s e C ↦
      cutWave k s u * cutWave k t u * (outputValue k F (cutSystem k C s e (cutBits k t)) -
        outputValue k F (plainCut k C s e)))
  rw [native_rows,bothMean]
  simp only [he,rowMean,← Span.sum_E]
  have hh (s : Secret k) (e : NoiseT) :
      (∑ u, 𝔼 C, 𝔼 t, cutWave k s u * cutWave k t u *
        (outputValue k F (cutSystem k C s e (cutBits k t)) -
          outputValue k F (plainCut k C s e))) =
      (𝔼 C, outputValue k F (cutSystem k C s e (cutBits k s))) -
        𝔼 C, outputValue k F (plainCut k C s e) := by
    rw [← Finset.expect_sum_comm,← Finset.expect_sub_distrib]
    exact Finset.expect_congr rfl fun C _ ↦ wave_recover k s (fun t ↦
      outputValue k F (cutSystem k C s e (cutBits k t)) - outputValue k F (plainCut k C s e))
  simp only [hh,SquaredBias.expectation_sub]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
