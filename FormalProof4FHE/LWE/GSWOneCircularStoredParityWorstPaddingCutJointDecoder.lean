import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointLaw

/-! # Substituting the genuine decoder for all exterior bits simultaneously -/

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

theorem joint_read_transfer (hk : 3 ≤ k) (r : Slots k) (U S : Finset (Fin N))
    (G : JointTest k) (f : System k → Secret k)
    (u v : Secret k → System k → Secret k)
    (hu : ∀ s X, f X = s → u s X = v s X) :
    jointRead k hk r U S G u ≤
      jointRead k hk r U S G v + equationRisk k f (narrowPrecision k) := by
  unfold jointRead rowMean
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

theorem joint_distance (hk : 3 ≤ k) (r : Slots k) (U S : Finset (Fin N))
    (G : JointTest k) (f : System k → Secret k) :
    |jointRead k hk r U S G (fun _ ↦ f) - jointRead k hk r U S G (fun s _ ↦ s)| ≤
      equationRisk k f (narrowPrecision k) := by
  have h₁ := joint_read_transfer k hk r U S G f (fun _ ↦ f) (fun s _ ↦ s) (fun _ _ h ↦ h)
  have h₂ := joint_read_transfer k hk r U S G f (fun s _ ↦ s) (fun _ ↦ f) (fun _ _ h ↦ h.symm)
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

noncomputable def jointDeviation (hk : 3 ≤ k) (r : Slots k) (U S : Finset (Fin N))
    (f : System k → Secret k) (G : JointTest k) :=
  |jointRead k hk r U S G (fun _ ↦ f) - jointIndependent k U G|

theorem joint_read_bound {dim : ℕ → ℕ} (hl : Hard dim) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (hk : 3 ≤ i) (r : Slots i) (U S : Finset (Fin (dimension i)))
        (f : System i → Secret i) (G : JointTest i),
        U.card = dim i → U ⊆ S → (∀ t, Builds (systemWires i) {G t} (J.eval i)) →
        jointDeviation i hk r U S f G ≤ equationRisk i f (narrowPrecision i) + ε i := by
  obtain ⟨ε,hε,h⟩ := joint_secret_hard hl J
  refine ⟨ε,hε,?_⟩
  intro i hk r U S f G hu hs hg
  exact (abs_sub_le _ _ _).trans (add_le_add (joint_distance i hk r U S G f)
    (h i hk r U S G hu hs hg))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
