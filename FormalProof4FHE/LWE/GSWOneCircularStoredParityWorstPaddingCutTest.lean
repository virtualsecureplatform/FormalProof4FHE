import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBits

/-! # Exact verification of arbitrary changes to binary cut labels -/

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

def cutSystem (C : Coefficients k) (s : Secret k) (e : NoiseT) (v : Edge k → Bool) :
    System k := fun j ↦ (C j - incident k j,
      dotProduct (binaryEmbed s) (C j) - (if v j then halfDigit k else 0) + e j)

theorem cut_phase (hk : 1 ≤ k) (C : Coefficients k) (s : Secret k) (e : NoiseT)
    (v : Edge k → Bool) (j : Edge k) :
    residual k s (productBit k s j) (cutSystem k C s e v j) =
      (if cutBits k s j then halfDigit k else 0) - (if v j then halfDigit k else 0) + e j := by
  simp only [cutSystem,residual,dotProduct_sub,cut_identity k hk]
  abel

theorem cut_correct (hk : 1 ≤ k) (g : System k → Secret k) (p : Picks k) (b : ℕ)
    (hb : 4*b < D) (C : Coefficients k)
    (h : universalAt k g p b (restrictMasks k p (C - incident k)))
    (s : Secret k) (e : NoiseT) (he : ∀ i, (mag (e i)).natAbs ≤ b)
    (v : Edge k → Bool) (hv : ∀ a, v (p a) = cutBits k s (p a)) :
    accepts k g b (cutSystem k C s e v) = true ↔ v = cutBits k s := by
  let X := cutSystem k C s e v
  have hx : universalAt k g p b (projection k p X) := h
  rw [accepts,decide_eq_true_eq]
  constructor
  · intro hc
    have hu : g X = s := by
      apply selected_unique k g p b X hx s _ _ hc
      intro a
      change (mag (residual k s _ (cutSystem k C s e v (p a)))).natAbs ≤ b
      rw [cut_phase k hk,hv,sub_self,zero_add]
      exact he _
    change consistent k (g X) X b at hc
    rw [hu] at hc
    funext j
    have ht := centeredRepr_sub_natAbs_le
      (residual k s (productBit k s j) (X j)) (e j)
    have hm := ht.trans (Nat.add_le_add (hc j) (he j))
    rw [show X = cutSystem k C s e v from rfl,cut_phase k hk,add_sub_cancel_right] at hm
    have hn := half_separated k hk b hb
    cases h₁ : v j <;> cases h₂ : cutBits k s j <;> try rfl
    all_goals simp [h₁,h₂] at hm
    · omega
    have hv' := (centeredRepr_sub_natAbs_le (e j)
      (residual k s (productBit k s j) (X j))).trans (Nat.add_le_add (he j) (hc j))
    simp [X,cut_phase k hk,h₁,h₂] at hv'
    omega
  rintro rfl
  have hc : consistent k s (cutSystem k C s e (cutBits k s)) b := by
    intro j
    rw [cut_phase k hk,sub_self,zero_add]
    exact he j
  rw [h _ rfl s hc]
  exact hc

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
