import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutScaleFamily

/-! # Restoring the product by integer scaling and bounded mask offsets -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)


local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k


open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)


open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.Flip.Original (size size_eq)

def lowOffset (t : ℕ) (C : Coefficients k) : Coefficients k :=
  fun j i ↦ ((C j i).val % t : ℕ)

def rescaleMasks (t : ℕ) (C A : Coefficients k) : Coefficients k :=
  fun j i ↦ (t:T) * A j i + lowOffset k t C j i

def rescaleRows (t : ℕ) (C : Coefficients k) (X : System k) : System k :=
  fun j ↦ ((fun i ↦ (t:T) * (X j).1 i + lowOffset k t C j i), (t:T) * (X j).2)

def rescaleErrors (t : ℕ) (C : Coefficients k) (s : Secret k) (e : NoiseT) : NoiseT :=
  fun j ↦ (t:T)*e j - dotProduct (binaryEmbed s) (lowOffset k t C j)

theorem offset_norm (t : ℕ) (ht : 0 < t) (C : Coefficients k) (s : Secret k) (j : Edge k) :
    (mag (dotProduct (binaryEmbed s) (lowOffset k t C j))).natAbs ≤ N*t := by
  unfold dotProduct
  refine (centeredRepr_finset_sum_natAbs_le _ _).trans ?_
  refine le_trans (b := ∑ _ : Fin N, t) (Finset.sum_le_sum ?_) (by simp)
  intro i _
  simp only [binaryEmbed]
  split
  · rw [one_mul]
    exact (centeredRepr_natCast_natAbs_le _).trans (Nat.mod_lt _ ht).le
  rw [zero_mul]
  simpa using (centeredRepr_natCast_natAbs_le (q := D*D) 0).trans (Nat.zero_le t)

theorem rescale_error_bound (t b : ℕ) (ht : 0 < t) (C : Coefficients k)
    (s : Secret k) (e : NoiseT) (he : inBox k b e) :
    inBox k (t*(b+N)) (rescaleErrors k t C s e) := by
  intro j
  rw [mul_add,mul_comm t N]
  exact (centeredRepr_sub_natAbs_le _ _).trans
    (Nat.add_le_add ((centeredRepr_mul_natAbs_le _ _).trans
      (Nat.mul_le_mul (centeredRepr_natCast_natAbs_le _) (he j))) (offset_norm k t ht C s j))

theorem rescale_rows (hk : 1 ≤ k) (t u : ℕ) (hu : t*u = D) (C A : Coefficients k)
    (s : Secret k) (e : NoiseT) :
    rescaleRows k t C (amplitudeRows k Finset.univ A s e (u:T)) =
      equations k (rescaleMasks k t C A) s (rescaleErrors k t C s e) := by
  funext j
  have hdot : dotProduct (binaryEmbed s) (rescaleMasks k t C A j) =
      (t:T) * dotProduct (binaryEmbed s) (A j) +
      dotProduct (binaryEmbed s) (lowOffset k t C j) := by
    simp only [dotProduct,rescaleMasks,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hx : (t:T) * u = ↑D := by rw [← Nat.cast_mul,hu]
  apply Prod.ext
  · rfl
  simp only [rescaleRows,amplitudeRows,omitInternal,labelledRows,internalMove,equations,
    rescaleErrors,Pi.add_apply,Finset.mem_univ,true_and,ite_true,map_zero,add_zero,hdot]
  cases ha : s j.val.1 <;> cases hb : s j.val.2 <;>
    simp [productBit,binaryEmbed,ha,hb,unit_coefficient k hk,mul_add,hx]
  ring

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
