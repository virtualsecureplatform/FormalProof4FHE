import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingFiberStep

/-! # Separating all multiplicities without increasing their total -/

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

variable {I : Type} [Fintype I] (a : I → Secret k)

def subtotal (u : I → ℕ) (x : I) (J : Finset (Fin N)) :=
  ∑ t, if ∀ j ∈ J, a t j = a x j then u t else 0

theorem subtotal_true (u : I → ℕ) (x : I) (J : Finset (Fin N))
    (i : Fin N) (hx : a x i = true) :
    subtotal k a u x (insert i J) = subtotal k a (keep k a u i) x J := by
  apply Finset.sum_congr rfl
  intro t _
  cases ht : a t i <;> simp [keep,ht,hx]

theorem subtotal_false (u : I → ℕ) (x : I) (J : Finset (Fin N))
    (i : Fin N) (hx : a x i = false) :
    subtotal k a u x (insert i J) + subtotal k a (keep k a u i) x J = subtotal k a u x J := by
  unfold subtotal
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  cases ht : a t i <;> simp [keep,ht,hx]

variable (X : System k) (b : ℕ) (h : ∀ t, consistent k (a t) X b)
include h

theorem balanced_subtotal (u v : I → ℕ) (hbal : balanced k a u v)
    (ht : tally u < D) (hb : 2 * (tally u * b) < D) (x : I) (J : Finset (Fin N)) :
    subtotal k a u x J = subtotal k a v x J := by
  induction J using Finset.induction_on generalizing u v with
  | empty => simpa [subtotal,tally] using hbal.1
  | @insert i J _ ih =>
    have he := ih (keep k a u i) (keep k a v i) (balanced_keep k a X b h u v hbal ht hb i)
      ((keep_le k a u i).trans_lt ht)
      ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right b (keep_le k a u i))).trans_lt hb)
    cases hx : a x i with
    | true => rw [subtotal_true k a u x J i hx,subtotal_true k a v x J i hx,he]
    | false =>
      have hu := subtotal_false k a u x J i hx
      rw [he,ih u v hbal ht hb] at hu
      exact Nat.add_right_cancel (hu.trans (subtotal_false k a v x J i hx).symm)

theorem balanced_equal (ha : Function.Injective a) (u v : I → ℕ) (hbal : balanced k a u v)
    (ht : tally u < D) (hb : 2 * (tally u * b) < D) : u = v := by
  funext x
  have he := balanced_subtotal k a X b h u v hbal ht hb x Finset.univ
  simpa [subtotal,← funext_iff,ha.eq_iff] using he

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
