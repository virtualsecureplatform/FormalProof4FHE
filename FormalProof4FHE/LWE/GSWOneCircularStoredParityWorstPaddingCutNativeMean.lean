import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPivotGates

/-! # Exact average over uniform masks and the native error sampler -/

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

local notation "errors" => ProbComp.sampleIID M (narrow k)

private theorem commute_mean {α β : Type} [Fintype α] [Fintype β]
    (P : ProbComp α) (Q : ProbComp β) (F : α → β → ℝ) :
    expectation P (fun x ↦ expectation Q (F x)) =
      expectation Q (fun y ↦ expectation P (fun x ↦ F x y)) := by
  simp only [expectation,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_left_comm _ _ _

def rowNoise (hk : 3 ≤ k) (r : Slots k) (e : Body k) : NoiseT :=
  fun j ↦ trim k hk (e (r j))

noncomputable def outputValue (F : System k → Bool) (X : System k) :=
  (probOutput (pure (F X) : ProbComp Bool) true).toReal

noncomputable def rowMean (hk : 3 ≤ k) (r : Slots k)
    (G : Secret k → (NoiseT) → Coefficients k → ℝ) :=
  expectation ($ᵗ Secret k) (fun s ↦ expectation errors (fun e ↦
    𝔼 C, G s (rowNoise k hk r e) C))

theorem native_rows (hk : 3 ≤ k) (r : Slots k) (F : System k → Bool) :
    nativeMean k hk r F =
      rowMean k hk r (fun s e C ↦ outputValue k F (plainCut k C s e)) := by
  have h (X : ProbComp (Batch k)) :
      (probOutput (X >>= fun x ↦ pure (F (baseRows k hk r x))) true).toReal =
        expectation X (fun x ↦ outputValue k F (baseRows k hk r x)) := by
    rw [probOutput_bind_eq_sum_fintype,ENNReal.toReal_sum (fun _ _ ↦
      ENNReal.mul_ne_top probOutput_ne_top probOutput_ne_top)]
    simp only [expectation,ENNReal.toReal_mul,outputValue]
  rw [nativeMean,h]
  simp only [LearningWithErrors.distr,binary,embeddedBatchProblem,Span.bind_E,expectation_pure]
  rw [commute_mean]
  unfold rowMean
  apply congrArg (expectation ($ᵗ Secret k))
  funext s
  rw [commute_mean]
  apply congrArg (expectation errors)
  funext e
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    ← selected_uniform k hk r]
  simp only [baseRows,Function.comp_apply,inject_native,plainCut]
  rfl

noncomputable def starMean (hk : 3 ≤ k) (r : Slots k) (p : Pivot k) (L : Schedule k)
    (F : System k → Bool) :=
  rowMean k hk r (fun s e C ↦ outputValue k F (cutSystem k C s e (starLabels k p L C s e)))

theorem row_congr (hk : 3 ≤ k) (r : Slots k)
    (G H : Secret k → (NoiseT) → Coefficients k → ℝ)
    (h : ∀ s e, (𝔼 C, G s e C) = 𝔼 C, H s e C) :
    rowMean k hk r G = rowMean k hk r H := by
  simp only [rowMean,h]

theorem star_native (hk : 3 ≤ k) (r : Slots k) (p : Pivot k) (L : Schedule k)
    (hl : lowSchedule k L) (F : System k → Bool) :
    nativeMean k hk r (F ∘ pivotRows k p L) = starMean k hk r p L F := by
  rw [native_rows]
  unfold starMean
  apply row_congr
  intro s e
  have ht (X : System k) : outputValue k (F ∘ pivotRows k p L) X =
      outputValue k F (pivotRows k p L X) := rfl
  simp only [ht]
  exact star_law k (by omega) p L hl s e (outputValue k F)

theorem star_secure (hl : Hard dimension) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (hk : 3 ≤ i) (r : Slots i) (p : Pivot i) (L : Schedule i) (F : System i → Bool),
        lowSchedule i L → scheduleReady i L (P.eval i) →
        Builds (systemWires i) {F} (J.eval i) →
        |starMean i hk r p L F - uniformMean i F| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := transformed_secure hl (pivotCost P) J
  refine ⟨ε,hε,?_⟩
  intro i hk r p L F ho hg hf
  rw [← star_native i hk r p L ho F]
  exact h i hk r _ F (pivot_injective i (by omega) p L ho) (pivot_gates i (by omega) p L P hg) hf

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
