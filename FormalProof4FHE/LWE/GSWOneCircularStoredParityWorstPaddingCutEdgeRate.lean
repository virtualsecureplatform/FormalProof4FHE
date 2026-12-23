import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPin

/-! # The XOR of two secret bits is unpredictable from the native rows -/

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

noncomputable def edgeRate (hk : 3 ≤ k) (r : Slots k) (j : Edge k) (G : System k → Bool) :=
  rowMean k hk r (fun s e C ↦ if G (plainCut k C s e) = cutBits k s j then (1:ℝ) else 0)

theorem edge_rate_gap (hk : 3 ≤ k) (r : Slots k) (j : Edge k) (G : System k → Bool) :
    edgeRate k hk r j G - 1/2 =
      ∑ p : Bool × Bool, edgeSign p * faceGap k hk r (pinMask k j) (pinValue k j p) G := by
  have he : rowMean k hk r (fun s _ _ ↦ baseline (uniformMean k G) (cutBits k s j)) = 1/2 := by
    simp only [rowMean,Finset.expect_const Finset.univ_nonempty,expectation_const]
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
      edge_baseline]
  have hh (H₁ H₂ : Secret k → (NoiseT) → Coefficients k → ℝ) :
      rowMean k hk r H₁ - rowMean k hk r H₂ =
        rowMean k hk r (fun s e C ↦ H₁ s e C - H₂ s e C) := by
    simp only [rowMean,SquaredBias.expectation_sub,Finset.expect_sub_distrib]
  rw [← he,edgeRate,hh]
  simp only [pin_score,faceGap,rowMean,Finset.expect_sum_comm,← Finset.mul_expect,
    Span.sum_E,expectation_const_mul]

theorem edge_unpredictable (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (hk : 3 ≤ i) (r : Slots i) (j : Edge i) (G : System i → Bool),
        Builds (systemWires i) {G} (J.eval i) → |edgeRate i hk r j G - 1/2| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := face_secure hl J
  have ht := negligible_ofReal_add hε hε
  refine ⟨_,negligible_ofReal_add ht ht,?_⟩
  intro i hk r j G hg
  rw [edge_rate_gap]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans
    (b := ∑ _p : Bool × Bool, ε i) (Finset.sum_le_sum ?_) ?_)
  · intro p _
    rw [abs_mul,show |edgeSign p| = 1 by unfold edgeSign; split <;> norm_num,one_mul]
    exact h i hk r _ _ G hg
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,le_refl]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
