import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutExteriorSecure

/-! # List recovery with all exterior bits available to the circuit family -/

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


noncomputable def exteriorHit (hk : 3 ≤ k) (r : Slots k) (σ : Order d k)
    (g : extBits → Fin m → System k → Secret k) :=
  rowMean k hk r (fun s e C ↦ flag (∃ a, g (disclose k σ s) a (plainCut k C s e) = s))

theorem exterior_check (hk : 3 ≤ k) (r : Slots k) (σ : Order d k)
    (g : extBits → Fin m → System k → Secret k) :
    exteriorHit k hk r σ g ≤ exteriorMean k hk r σ
      (fun b ↦ foldList k (g b) (narrowPrecision k)) := by
  unfold exteriorHit exteriorMean rowMean
  apply Span.mono_E
  intro s
  unfold expectation
  apply Finset.sum_le_sum
  intro e _
  by_cases he : e ∈ support (ProbComp.sampleIID (count k) (narrow k))
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    apply Finset.expect_le_expect
    intro C _
    simp only [flag]
    split
    · rename_i h
      have ht := fold_complete k (by omega) C s (rowNoise k hk r e) (narrowPrecision k)
        (fun j ↦ (trim_norm k hk _).trans (narrow_support_bound k _
          (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he (r j)))) (fun _ ↦ false) (g (disclose k σ s)) h
      simp only [plainCut] at *
      simp [outputValue,ht]
    exact ENNReal.toReal_nonneg
  simp [probOutput_eq_zero_of_not_mem_support he]


theorem exterior_list_hard {dim : ℕ → ℕ} (hl : Hard dim) (J M : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : 3 ≤ i) (r : Slots i) (σ : Order (dim i) i)
        (g : Prediction.Bits (dimension i - dim i) → Fin (M.eval i) → System i → Secret i),
        (∀ b a o, Builds (systemWires i) {fun X ↦ g b a X o} (J.eval i)) →
        exteriorHit i hk r σ g ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := exterior_secure hl (foldListCost J M)
  refine ⟨_,negligible_ofReal_add collision_small hε,?_⟩
  filter_upwards [narrow_fold_radius] with i hb
  intro hk r σ g hg
  have ht := h i hk r σ _ (fun b ↦ fold_list_gates i (by omega) J M (g b) (hg b)
    (narrowPrecision i))
  refine (exterior_check i hk r σ g).trans
    ((sub_le_iff_le_add'.mp (abs_le.mp ht).2).trans (add_le_add ?_ le_rfl))
  conv_rhs => rw [← Finset.expect_const
    (Finset.univ_nonempty (α := Prediction.Bits (dimension i - dim i))) (2/(2:ℝ)^dimension i)]
  exact Finset.expect_le_expect (fun b _ ↦ fold_uniform i hk (g b) _ hb)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
