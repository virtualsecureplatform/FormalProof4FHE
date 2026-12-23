import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPunctureLaw

/-! # Hiding the target bit even given every exterior coordinate -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)


local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k


open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)


theorem puncture_hiding {dim : ℕ → ℕ} (hl : Hard dim) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (hk : 3 ≤ i) (r : Slots i) (σ : Order (dim i) i) (p : Fin (dimension i - dim i))
        (G : BitProbe i), (∀ t a, Builds (systemWires i) {G t a} (J.eval i)) →
        |punctureMean i hk r σ p G - punctureMean i hk r σ p (swapBit i G)| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := exterior_secure hl (injectCost+J)
  refine ⟨_,negligible_ofReal_add hε hε,?_⟩
  intro i hk r σ p G hg
  rw [← puncture_law,← puncture_law]
  have ha := h i hk r σ _ (puncture_gates i hk σ p G J hg)
  have hb := h i hk r σ _ (puncture_gates i hk σ p (swapBit i G) J (fun t a ↦ hg t (!a)))
  rw [← puncture_uniform] at hb
  exact (abs_sub_le _ _ _).trans (add_le_add ha ((abs_sub_comm _ _).le.trans hb))

noncomputable def probeMean (hk : 3 ≤ k) (r : Slots k) (σ : Order d k)
    (p : Fin (N-d)) (G : BitProbe k) (u : Secret k → System k → Secret k) :=
  rowMean k hk r (fun s e A ↦ outputValue k
    (G (knownPart k σ p (disclose k σ s)) (u s (equations k A s e) (σ (.inr p))))
    (punctured k σ p A s e))

theorem probe_transfer (hk : 3 ≤ k) (r : Slots k) (σ : Order d k)
    (p : Fin (N-d)) (G : BitProbe k) (f : System k → Secret k)
    (u v : Secret k → System k → Secret k)
    (hu : ∀ s X, f X = s → u s X = v s X) :
    probeMean k hk r σ p G u ≤
      probeMean k hk r σ p G v + equationRisk k f (narrowPrecision k) := by
  unfold probeMean rowMean
  rw [← expectation_const ($ᵗ Secret k) (equationRisk k f (narrowPrecision k)),
    ← expectation_add]
  apply Span.mono_E
  intro s
  rw [← expectation_const (ProbComp.sampleIID (count k) (narrow k))
    (equationRisk k f (narrowPrecision k)),← expectation_add]
  unfold expectation
  apply Finset.sum_le_sum
  intro e _
  by_cases he : e ∈ support (ProbComp.sampleIID (count k) (narrow k))
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only [equationRisk]
    rw [← Finset.expect_add_distrib]
    apply Finset.expect_le_expect
    intro A _
    split
    · rename_i hd
      have hh := hd s (rowNoise k hk r e) (fun j ↦
        (trim_norm k hk _).trans (narrow_support_bound k _
          (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he (r j))))
      rw [hu _ _ hh,add_zero]
    have hv (F : System k → Bool) (X : System k) :
        outputValue k F X = if F X then 1 else 0 := by
      cases hx : F X <;> simp [outputValue,hx]
    rw [hv,hv]
    split <;> split <;> norm_num
  simp [probOutput_eq_zero_of_not_mem_support he]

theorem probe_distance (hk : 3 ≤ k) (r : Slots k) (σ : Order d k)
    (p : Fin (N-d)) (G : BitProbe k) (f : System k → Secret k) :
    |probeMean k hk r σ p G (fun _ ↦ f) - punctureMean k hk r σ p G| ≤
      equationRisk k f (narrowPrecision k) := by
  have h₁ := probe_transfer k hk r σ p G f (fun _ ↦ f) (fun s _ ↦ s) (fun _ _ h ↦ h)
  have h₂ := probe_transfer k hk r σ p G f (fun s _ ↦ s) (fun _ ↦ f) (fun _ _ h ↦ h.symm)
  change |probeMean k hk r σ p G (fun _ ↦ f) - probeMean k hk r σ p G (fun s _ ↦ s)| ≤ _
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
