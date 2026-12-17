import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCarryRound

/-! # Eliminating approximate relations between low mask rows -/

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

abbrev Relations := Edge k → Edge k → T

def mixRow (c z : Edge k → T) (y : T) := y - ∑ j, c j * z j

def mixMasks (X : System k) (C : Relations k) : Coefficients k :=
  fun j i ↦ mixRow k (C j) (fun l ↦ (X l).1 i) ((X j).1 i)

def mixSystem (X : System k) (C : Relations k) (d : Labels k) : System k :=
  fun j ↦ (mixMasks k X C j,
    mixRow k (C j) (fun l ↦ (X l).2 - embedDigit k (d l)) ((X j).2))

def mixLabels (v : Labels k) (C : Relations k) (d : Labels k) : Labels k :=
  fun j ↦ v j - ∑ l, lower k (C j l) * (v l - d l)

theorem embed_scalar (c : T) (u : Z) :
    embedDigit k (lower k c * u) = c * embedDigit k u := by
  have hc : lower k c = (↑c.val : Z) :=
    (congrArg (lower k) (ZMod.natCast_zmod_val c)).symm.trans (map_natCast _ _)
  rw [hc,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val]

theorem mixed_dot (s : Secret k) (X : System k) (C : Relations k) (j : Edge k) :
    dotProduct (binaryEmbed s) (mixMasks k X C j) =
      mixRow k (C j) (fun l ↦ dotProduct (binaryEmbed s) (X l).1)
        (dotProduct (binaryEmbed s) (X j).1) := by
  simp only [mixMasks,mixRow,dotProduct,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  refine congrArg (fun z : T ↦ dotProduct (binaryEmbed s) (X j).1 - z) ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem mixed_residual (s : Secret k) (X : System k) (C : Relations k) (d : Labels k)
    (j : Edge k) :
    residual k s (mixLabels k (productBit k s) C d j) (mixSystem k X C d j) =
      mixRow k (C j) (fun l ↦ residual k s (productBit k s l) (X l))
        (residual k s (productBit k s j) (X j)) := by
  simp only [residual,mixSystem,mixed_dot,mixLabels,map_sub,map_sum,embed_scalar,mixRow,
    mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  abel

def loadRow (c : Edge k → T) := 1 + ∑ l, (mag (c l)).natAbs

theorem mixed_error (s : Secret k) (X : System k) (C : Relations k) (d : Labels k)
    (b : ℕ) (h : consistent k s X b) (j : Edge k) :
    (mag (residual k s (mixLabels k (productBit k s) C d j) (mixSystem k X C d j))).natAbs ≤
      loadRow k (C j) * b := by
  rw [mixed_residual,mixRow,loadRow,add_mul,one_mul,Finset.sum_mul]
  refine (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (h j) ?_)
  apply (centeredRepr_finset_sum_natAbs_le _ _).trans
  exact Finset.sum_le_sum fun l _ ↦ (centeredRepr_mul_natAbs_le _ _).trans
    (Nat.mul_le_mul_left _ (h l))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
