import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutUniqueFamily

/-! # One-sided tests on a completely uniform system -/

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

def coversCuts (F G : System k → Bool) :=
  ∀ X t, F (labelInput k t X) = true → G X = true

def hasCut (F : System k → Bool) (X : System k) : Bool :=
  decide (∃ t, F (labelInput k t X) = true)

theorem exact_cover (F : System k → Bool) : coversCuts k F (hasCut k F) := by
  intro X t ht
  exact decide_eq_true ⟨t,ht⟩

private theorem support_floor {α : Type} [Fintype α] (p : ProbComp α)
    (a : ℝ) (G : α → ℝ) (h : ∀ x, x ∈ support p → a ≤ G x) :
    a ≤ expectation p G := by
  rw [← expectation_const p a]
  unfold expectation
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x ∈ support p
  · exact mul_le_mul_of_nonneg_left (h x hx) ENNReal.toReal_nonneg
  simp [probOutput_eq_zero_of_not_mem_support hx]

theorem cover_native (hk : 3 ≤ k) (r : Slots k) (F G : System k → Bool)
    (hc : coversCuts k F G) :
    1 - cutRisk k F (narrowPrecision k) ≤ nativeMean k hk r G := by
  rw [native_rows,rowMean]
  apply support_floor
  intro s _
  apply support_floor
  intro e hx
  have he (l : Edge k) : (mag (rowNoise k hk r e l)).natAbs ≤ narrowPrecision k :=
    (trim_norm k hk _).trans (narrow_support_bound k _
      (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e hx (r l)))
  unfold cutRisk
  conv_lhs => lhs; rw [← Finset.expect_const (Finset.univ_nonempty (α := Coefficients k)) (1:ℝ)]
  rw [← Finset.expect_sub_distrib]
  apply Finset.expect_le_expect
  intro C _
  split
  · rename_i h
    have hg := hc (plainCut k C s (rowNoise k hk r e)) s (by
      rw [label_plain]
      exact (h s _ he _).mpr rfl)
    simp [outputValue,hg]
  rw [sub_self]
  exact ENNReal.toReal_nonneg

theorem cover_transfer (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i, 3 ≤ i → ∀ F G : System i → Bool, coversCuts i F G →
        Builds (systemWires i) {G} (P.eval i) →
        1 - uniformMean i G ≤ cutRisk i F (narrowPrecision i) + ε i := by
  obtain ⟨ε,hε,h⟩ := independent_cut_secure hl P
  refine ⟨ε,hε,?_⟩
  intro i hk F G hc hg
  obtain ⟨r⟩ := slots_exist i
  have hu := h i hk r (fun _ ↦ false) G hg
  rw [← native_uniform_gap] at hu
  linarith only [cover_native i hk r F G hc,(abs_le.mp hu).2]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
