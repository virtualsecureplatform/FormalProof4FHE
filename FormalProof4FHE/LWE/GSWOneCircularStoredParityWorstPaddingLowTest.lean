import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingLowUnique

/-! # Public recognition of the whole vector of masked products -/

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

abbrev Labels := Edge k → Z

def labelled (C : Coefficients k) (s : Secret k) (e : NoiseT) (v : Labels k) : System k :=
  fun j ↦ (C j, dotProduct (binaryEmbed s) (C j) + embedDigit k (v j) + e j)

noncomputable def accepts (g : System k → Secret k) (b : ℕ) (X : System k) : Bool :=
  decide (consistent k (g X) X b)

def recognizes (F : System k → Bool) (p : Picks k) (b : ℕ) (A : hi) :=
  ∀ (C : Coefficients k), restrictMasks k p C = A →
    ∀ (s : Secret k) (e : NoiseT), (∀ j, (mag (e j)).natAbs ≤ b) →
      ∀ v : Labels k, F (labelled k C s e v) = true ↔ v = productBit k s

theorem separated_digit (b : ℕ) (hb : 2*b < D) (u v : Z) (e : T)
    (he : (mag e).natAbs ≤ b) (h : (mag (embedDigit k u + e - embedDigit k v)).natAbs ≤ b) :
    u = v := by
  have ht := centeredRepr_sub_natAbs_le (embedDigit k u + e - embedDigit k v) e
  rw [show embedDigit k u + e - embedDigit k v - e = embedDigit k (u-v) by
    rw [map_sub]; abel,embed_norm] at ht
  by_contra hn
  have hp : 0 < (mag (u-v)).natAbs := by
    by_contra! hx
    have hz := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hx)
    rw [LatticeCrypto.centeredRepr_eq_valMinAbs] at hz
    have ha := ZMod.coe_valMinAbs (u-v)
    rw [hz,Int.cast_zero] at ha
    exact hn (sub_eq_zero.mp ha.symm)
  have := Nat.mul_le_mul_left D hp
  omega

theorem recognizes_of_universal (g : System k → Secret k) (p : Picks k) (b : ℕ)
    (hb : 2*b < D) (A : hi) (h : universalAt k g p b A) :
    recognizes k (accepts k g b) p b A := by
  rintro C rfl s e he v
  let X := labelled k C s e v
  have hx : universalAt k g p b (projection k p X) := h
  rw [accepts,decide_eq_true_eq]
  constructor
  · intro hc
    have hs : fitsLow k s X b := by
      intro j
      exact ⟨e j,he j,by simp only [X,labelled,offsetBody,map_add,lower_embed]⟩
    have ht : fitsLow k (g X) X b := by
      intro j
      refine ⟨_,hc j,?_⟩
      simp only [X,offsetBody,residual,add_sub_cancel]
    have hy : g X = s := low_unique k g p b X hx _ _ ht hs
    change consistent k (g X) X b at hc
    rw [hy] at hc
    funext j
    apply separated_digit k b hb _ _ _ (he j)
    have hj := hc j
    simp only [X,labelled,residual,add_assoc,add_sub_add_left_eq_sub] at hj
    exact hj
  · rintro rfl
    have hc : consistent k s (equations k C s e) b := by
      intro j
      simpa only [residual,equations,add_sub_cancel_left] using he j
    change consistent k (g (equations k C s e)) _ _
    rw [h _ rfl s hc]
    exact hc

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
