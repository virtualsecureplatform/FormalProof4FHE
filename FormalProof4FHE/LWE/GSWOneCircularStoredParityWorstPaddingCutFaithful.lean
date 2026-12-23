import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutParityFamily

/-! # Simultaneous uniqueness over all cut translations of a native sample -/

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

def faithful (F : System k → Bool) (s : Secret k) (X : System k) :=
  ∀ t, F (labelInput k t X) = true → cutBits k t = cutBits k s

theorem faithful_pins (j : Edge k) (F : System k → Bool) (s : Secret k) (X : System k)
    (h : faithful k F s X) : (pinnedLabels k j F X).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro t ht u hu
  obtain ⟨_,ha,_,hb⟩ := Finset.mem_filter.mp ht
  obtain ⟨_,hc,_,hd⟩ := Finset.mem_filter.mp hu
  rcases (cut_fiber k u t).mp ((h t hb).trans (h u hd).symm) with he|he
  · exact he
  rw [he] at ha
  simp [hc] at ha

noncomputable def tableCost : ℝ := (2:ℝ)^N * packCost k

theorem table_false (hk : 1 ≤ k) (b : ℕ) (hb : 4*b < D)
    (F : System k → Bool) (hf : soundTest k F b) (s : Secret k) (e : NoiseT)
    (he : ∀ j, (mag (e j)).natAbs ≤ b) :
    (𝔼 C, if faithful k F s (plainCut k C s e) then (0:ℝ) else 1) ≤ tableCost k := by
  let G (t : Secret k) (C : Coefficients k) :=
    if cutBits k t = cutBits k s then (0:ℝ) else
      outputValue k F (cutSystem k C s e (cutBits k t))
  refine le_trans (b := 𝔼 C, ∑ t, G t C) (Finset.expect_le_expect ?_) ?_
  · intro C _
    have hn (t : Secret k) (_ : t ∈ Finset.univ) : 0 ≤ G t C := by
      unfold G
      split
      · exact le_rfl
      exact ENNReal.toReal_nonneg
    split
    · exact Finset.sum_nonneg hn
    rename_i h
    unfold faithful at h
    push Not at h
    obtain ⟨t,ht,hx⟩ := h
    rw [label_plain] at ht
    refine le_trans ?_ (Finset.single_le_sum hn (Finset.mem_univ t))
    simp [G,hx,ht,outputValue]
  rw [Finset.expect_sum_comm]
  refine le_trans (b := ∑ _t : Secret k, packCost k) (Finset.sum_le_sum ?_) ?_
  · intro t _
    by_cases hh : cutBits k t = cutBits k s
    · simp only [G,hh,ite_true,Finset.expect_const Finset.univ_nonempty]
      unfold packCost
      positivity
    simp only [G,ite_eq_right hh]
    exact false_cut k hk b hb F hf s e he _ hh
  simp [tableCost,Secret]

theorem table_tiny (hk : 3 ≤ k) : tableCost k ≤ 1/(2:ℝ)^N := by
  have ht := edge_capacity k hk
  have ha : N+N+N ≤ E₀ := by omega
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ha
  rw [pow_add,pow_add] at h
  rw [tableCost,packCost,← mul_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
