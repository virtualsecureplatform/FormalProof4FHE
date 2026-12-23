import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingEigenFamily

/-! # Decoding the high digit with a centered noise margin -/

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

def nearestDigit (x : T) := upperDigit k (x + ↑(D / 2))

theorem nearest_bound (x : T) :
    (mag (x - embedDigit k (nearestDigit k x))).natAbs ≤ D / 2 := by
  let a := (x + (↑(D / 2) : T)).val % D
  have ha : a < D := Nat.mod_lt _ (NeZero.pos D)
  have he : x - embedDigit k (nearestDigit k x) = ((↑a - ↑(D/2 : ℕ) : ℤ) : T) := by
    rw [nearestDigit,embed_upper]
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
    unfold a
    abel
  rw [he]
  exact (centeredRepr_intCast_natAbs_le _).trans (by omega)

theorem nearest_exact (x : T) (z : Z)
    (h : 2 * (mag (x - embedDigit k z)).natAbs < D) : nearestDigit k x = z := by
  have h₁ := centeredRepr_sub_natAbs_le (x - embedDigit k z) (x - embedDigit k (nearestDigit k x))
  rw [show x - embedDigit k z - (x - embedDigit k (nearestDigit k x)) =
    embedDigit k (nearestDigit k x - z) by rw [map_sub]; abel,embed_norm] at h₁
  have h₂ := nearest_bound k x
  by_contra hn
  have hp : 0 < (mag (nearestDigit k x - z)).natAbs := by
    by_contra! hx
    have hz := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hx)
    rw [LatticeCrypto.centeredRepr_eq_valMinAbs] at hz
    have ht := ZMod.coe_valMinAbs (nearestDigit k x - z)
    rw [hz,Int.cast_zero] at ht
    exact hn (sub_eq_zero.mp ht.symm)
  have := Nat.mul_le_mul_left D hp
  omega

theorem nearest_low (x : T) (h : 2 * (mag (lower k x)).natAbs < D) :
    (mag (x - embedDigit k (nearestDigit k x))).natAbs ≤ (mag (lower k x)).natAbs := by
  let a : T := ↑(mag (lower k x))
  have he : lower k a = lower k x := by
    rw [show a = _ from rfl,map_intCast,LatticeCrypto.centeredRepr_eq_valMinAbs,ZMod.coe_valMinAbs]
  let z := upperDigit k (x-a)
  have hx : x - embedDigit k z = a := sub_eq_iff_eq_add.mpr (difference_high k a x he).symm
  have ha : (mag (x - embedDigit k z)).natAbs ≤ (mag (lower k x)).natAbs := by
    rw [hx]
    exact centeredRepr_intCast_natAbs_le _
  rw [nearest_exact k x z (by omega)]
  exact ha

def spread (a : VectorT) := ∑ i, (mag (lower k (a i))).natAbs

theorem nearest_dot (s : Secret k) (a : VectorT) (ha : 2 * spread k a < D) :
    (mag (dotProduct (binaryEmbed s) a -
      embedDigit k (dotProduct (binaryEmbed s) (nearestDigit k ∘ a)))).natAbs ≤ spread k a := by
  simp only [dotProduct,map_sum,← Finset.sum_sub_distrib,Function.comp_apply]
  refine (centeredRepr_finset_sum_natAbs_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  have hl : (mag (lower k (a i))).natAbs ≤ spread k a :=
    Finset.single_le_sum (f := fun l ↦ (mag (lower k (a l))).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  cases h : s i
  · simp [binaryEmbed,h,LatticeCrypto.centeredRepr_eq_valMinAbs]
  simpa [binaryEmbed,h] using nearest_low k (a i) (by omega)

theorem nearest_row (s : Secret k) (x : Equation k) (v : Z) (b : ℕ)
    (he : (mag (residual k s v x)).natAbs ≤ b) (ht : 2 * (b + spread k x.1) < D) :
    nearestDigit k x.2 = v + dotProduct (binaryEmbed s) (nearestDigit k ∘ x.1) := by
  apply nearest_exact
  have hh := (centeredRepr_add_natAbs_le _ _).trans
    (Nat.add_le_add he (nearest_dot k s x.1 (by omega)))
  rw [map_add,show x.2 - (embedDigit k v + embedDigit k
      (dotProduct (binaryEmbed s) (nearestDigit k ∘ x.1))) = residual k s v x +
      (dotProduct (binaryEmbed s) x.1 - embedDigit k
      (dotProduct (binaryEmbed s) (nearestDigit k ∘ x.1))) by unfold residual; abel]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hh) ht

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
