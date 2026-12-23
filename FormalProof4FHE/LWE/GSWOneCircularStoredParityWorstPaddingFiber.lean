import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingJointLeakage

/-! # Short relations in a noisy product fiber -/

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

def tally (u : I → ℕ) := ∑ t, u t

def keep (u : I → ℕ) (i : Fin N) (t : I) := if a t i then u t else 0

def balanced (u v : I → ℕ) :=
  tally u = tally v ∧ ∀ i, tally (keep k a u i) = tally (keep k a v i)

theorem keep_le (u : I → ℕ) (i : Fin N) : tally (keep k a u i) ≤ tally u := by
  apply Finset.sum_le_sum
  intro t _
  unfold keep
  split <;> omega

theorem keep_cast (u : I → ℕ) (i : Fin N) :
    (↑(tally (keep k a u i)) : T) = ∑ t, (u t:T) * binaryEmbed (a t) i := by
  simp only [tally,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro t _
  unfold keep binaryEmbed
  split <;> simp

theorem tally_cast_pair (u : I → ℕ) (p : Edge k) :
    (↑(tally (keep k a (keep k a u p.val.1) p.val.2)) : Z) =
      ∑ t, (u t:Z) * productBit k (a t) p := by
  simp only [tally,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [keep,productBit,binaryEmbed]
  split_ifs <;> simp

theorem affine_sum (u : I → ℕ) (x : Equation k) :
    (∑ t, (u t:T) * (x.2 - dotProduct (binaryEmbed (a t)) x.1)) =
      (tally u:T) * x.2 - ∑ i, (tally (keep k a u i):T) * x.1 i := by
  simp only [mul_sub,Finset.sum_sub_distrib,dotProduct,Finset.mul_sum,keep_cast,
    Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ (α := I)) (t := Finset.univ (α := Fin N))]
  simp only [tally,Nat.cast_sum,Finset.sum_mul]

def noiseSum (X : System k) (u : I → ℕ) (p : Edge k) :=
  ∑ t, (u t:T) * residual k (a t) (productBit k (a t) p) (X p)

theorem noiseSum_bound (X : System k) (b : ℕ) (h : ∀ t, consistent k (a t) X b)
    (u : I → ℕ) (p : Edge k) :
    (mag (noiseSum k a X u p)).natAbs ≤ tally u * b := by
  rw [tally,Finset.sum_mul]
  refine (centeredRepr_finset_sum_natAbs_le _ _).trans (Finset.sum_le_sum ?_)
  intro t _
  exact (centeredRepr_mul_natAbs_le _ _).trans
    (Nat.mul_le_mul (centeredRepr_natCast_natAbs_le _) (h t p))

theorem affine_split (X : System k) (u : I → ℕ) (p : Edge k) :
    (∑ t, (u t:T) * ((X p).2 - dotProduct (binaryEmbed (a t)) (X p).1)) =
      noiseSum k a X u p +
      embedDigit k (↑(tally (keep k a (keep k a u p.val.1) p.val.2))) := by
  rw [tally_cast_pair,map_sum,noiseSum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [show (u t:Z) * productBit k (a t) p = u t • productBit k (a t) p by
    rw [nsmul_eq_mul],map_nsmul,nsmul_eq_mul,residual]
  ring

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
