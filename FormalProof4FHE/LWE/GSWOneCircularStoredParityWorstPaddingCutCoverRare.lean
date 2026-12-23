import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutCover

/-! # Few uniform systems have any accepted cut translation -/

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

def uniformCutRows (s : Secret k) : ((NoiseT) × Coefficients k) ≃ System k where
  toFun x := plainCut k x.2 s x.1
  invFun X := (fun j ↦ (X j).2 - dotProduct (binaryEmbed s) ((X j).1 + incident k j),
    fun j ↦ (X j).1 + incident k j)
  left_inv x := by
    ext <;> simp [plainCut,cutSystem]
  right_inv X := by
    funext j
    simp [plainCut,cutSystem]

theorem uniform_consistency (hk : 1 ≤ k) (b : ℕ) (hb : 4*b < D) (t : Secret k) :
    (𝔼 X, if consistent k t X b then (1:ℝ) else 0) ≤ 1/2^E₀ := by
  let s : Secret k := fun i ↦ !t i
  have hn : s ≠ t := by
    intro h
    have hd : 0 < N := by change 0 < 2*(k+1)^5*1; positivity
    have ha := congrFun h ⟨0,hd⟩
    simp [s] at ha
  let G := fun X ↦ if consistent k t X b then (1:ℝ) else 0
  have he : (𝔼 X, G X) = 𝔼 x, G (uniformCutRows k s x) :=
    (Fintype.expect_equiv (uniformCutRows k s) _ G (fun _ ↦ rfl)).symm
  change (𝔼 X, G X) ≤ _
  rw [he,← Finset.univ_product_univ,Finset.expect_product]
  conv_rhs => rw [← Finset.expect_const (Finset.univ_nonempty (α := NoiseT)) ((1:ℝ)/2^E₀)]
  apply Finset.expect_le_expect
  intro e _
  exact wrong_consistency k hk b hb s t hn e (fun _ ↦ false)

private theorem uniform_union (F : System k → Bool) (G : Secret k → System k → Bool)
    (p : ℝ) (h : ∀ X, F X = true → ∃ t, G t X = true)
    (hp : ∀ t, uniformMean k (G t) ≤ p) : uniformMean k F ≤ (2:ℝ)^N*p := by
  change (𝔼 X, outputValue k F X) ≤ _
  refine le_trans (b := 𝔼 X, ∑ t, outputValue k (G t) X) (Finset.expect_le_expect ?_) ?_
  · intro X _
    have hn (t : Secret k) (_ : t ∈ Finset.univ) : 0 ≤ outputValue k (G t) X :=
      ENNReal.toReal_nonneg
    cases hx : F X
    · simpa [outputValue,hx] using Finset.sum_nonneg hn
    obtain ⟨t,ht⟩ := h X hx
    refine le_trans ?_ (Finset.single_le_sum hn (Finset.mem_univ t))
    simp [outputValue,ht,hx]
  rw [Finset.expect_sum_comm]
  refine le_trans (b := ∑ _t : Secret k, p) (Finset.sum_le_sum (fun t _ ↦ hp t)) ?_
  simp [Secret]

theorem sound_uniform (hk : 1 ≤ k) (b : ℕ) (hb : 4*b < D)
    (F : System k → Bool) (hf : soundTest k F b) : uniformMean k F ≤ packCost k := by
  let G := fun t X ↦ decide (consistent k t X b)
  apply uniform_union k F G
  · intro X hx
    obtain ⟨t,ht⟩ := hf X hx
    exact ⟨t,decide_eq_true ht⟩
  intro t
  refine le_trans ?_ (uniform_consistency k hk b hb t)
  apply Finset.expect_le_expect
  intro X _
  by_cases h : consistent k t X b <;> simp [G,h]

theorem exact_cover_rare (hk : 3 ≤ k) (b : ℕ) (hb : 4*b < D)
    (F : System k → Bool) (hf : soundTest k F b) :
    uniformMean k (hasCut k F) ≤ 1/(2:ℝ)^N := by
  refine le_trans ?_ (table_tiny k hk)
  apply uniform_union k _ (fun t ↦ F ∘ labelInput k t)
  · intro X hx
    exact of_decide_eq_true hx
  intro t
  change uniformMean k (F ∘ shiftRows k (fun _ ↦ cutBits k t)) ≤ _
  rw [shift_uniform k (by omega) _ (fun _ ↦ ⟨fun _ ↦ 0,fun _ _ _ _ ↦ rfl⟩)]
  exact sound_uniform k (by omega) b hb F hf

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
