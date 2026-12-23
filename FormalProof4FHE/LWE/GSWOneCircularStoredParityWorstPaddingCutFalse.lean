import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPack

/-! # Bounding false acceptance without any hypothesis on decoder quality -/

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

theorem only_true_cut (hk : 1 ≤ k) (b : ℕ) (hb : 4*b < D)
    (C : Coefficients k) (s : Secret k) (e : NoiseT) (he : ∀ j, (mag (e j)).natAbs ≤ b)
    (v : Edge k → Bool) (hc : consistent k s (cutSystem k C s e v) b) :
    v = cutBits k s := by
  funext j
  have h₁ := (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (hc j) (he j))
  have h₂ := (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (he j) (hc j))
  have hh := half_separated k hk b hb
  cases ha : v j <;> cases hz : cutBits k s j <;> try rfl
  all_goals simp [cut_phase k hk,ha,hz] at h₁ h₂
  all_goals omega

def soundTest (F : System k → Bool) (b : ℕ) :=
  ∀ X, F X = true → ∃ t, consistent k t X b

theorem accepts_sound (g : System k → Secret k) (b : ℕ) :
    soundTest k (accepts k g b) b := by
  intro X hx
  exact ⟨g X,of_decide_eq_true hx⟩

noncomputable def packCost : ℝ := (2:ℝ)^N * (1/2^E₀)

theorem false_cut (hk : 1 ≤ k) (b : ℕ) (hb : 4*b < D)
    (F : System k → Bool) (hf : soundTest k F b)
    (s : Secret k) (e : NoiseT) (he : ∀ j, (mag (e j)).natAbs ≤ b)
    (v : Edge k → Bool) (hv : v ≠ cutBits k s) :
    (𝔼 C, outputValue k F (cutSystem k C s e v)) ≤ packCost k := by
  let G (t : Secret k) (C : Coefficients k) : ℝ :=
    if s ≠ t ∧ consistent k t (cutSystem k C s e v) b then 1 else 0
  refine le_trans (b := 𝔼 C, ∑ t, G t C) (Finset.expect_le_expect ?_) ?_
  · intro C _
    have hn (t : Secret k) (_ : t ∈ Finset.univ) : 0 ≤ G t C := by unfold G; split <;> norm_num
    cases hx : F (cutSystem k C s e v)
    · simpa [outputValue,hx] using Finset.sum_nonneg hn
    obtain ⟨t,ht⟩ := hf _ hx
    have hne : s ≠ t := by
      rintro rfl
      exact hv (only_true_cut k hk b hb C s e he v ht)
    refine le_trans ?_ (Finset.single_le_sum hn (Finset.mem_univ t))
    simp [G,hne,ht,outputValue,hx]
  rw [Finset.expect_sum_comm]
  refine le_trans (b := ∑ _t : Secret k, (1:ℝ)/2^E₀) (Finset.sum_le_sum ?_) ?_
  · intro t _
    by_cases hh : s = t
    · subst t
      simp [G]
    simp only [G,ne_eq,hh,true_and,not_false_eq_true]
    exact wrong_consistency k hk b hb s t hh e v
  simp [packCost,Secret]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
