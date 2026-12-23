import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingDouble

/-! # Rounding scaled noisy equations to one digit -/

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

def remDigit (x : T) : T := ↑(x.val % D)

theorem rem_bound (x : T) : (mag (remDigit k x)).natAbs ≤ D :=
  (centeredRepr_natCast_natAbs_le _).trans (Nat.mod_lt _ (NeZero.pos D)).le

theorem carries (s : Secret k) (a : Fin N → T) :
    (mag (dotProduct (binaryEmbed s) (remDigit k ∘ a))).natAbs ≤ N * D := by
  unfold dotProduct
  refine (centeredRepr_finset_sum_natAbs_le _ _).trans ?_
  refine le_trans (b := ∑ _ : Fin N, D) (Finset.sum_le_sum ?_) (by simp)
  intro i _
  simp only [binaryEmbed,Function.comp_apply]
  split
  · rw [one_mul]
    exact rem_bound k _
  rw [zero_mul]
  simpa using (centeredRepr_natCast_natAbs_le (q := D * D) 0).trans (Nat.zero_le D)

theorem embed_dot (s : Secret k) (a : Fin N → T) :
    embedDigit k (dotProduct (binaryEmbed s) (upperDigit k ∘ a)) =
      dotProduct (binaryEmbed s) a - dotProduct (binaryEmbed s) (remDigit k ∘ a) := by
  simp only [dotProduct,map_sum,← Finset.sum_sub_distrib,Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [binaryEmbed]
  split <;> simp [embed_upper,remDigit]

theorem scaled_round (s : Secret k) (a : Fin N → T) (z : T) (v u : Z)
    (b : ℕ) (h : (mag (z - (dotProduct (binaryEmbed s) a + embedDigit k v))).natAbs ≤ b) :
    (mag (upperDigit k ((u.val:T) * z) -
      (dotProduct (binaryEmbed s) (fun i ↦ upperDigit k ((u.val:T) * a i)) + u*v))).natAbs ≤
      b + N + 1 := by
  let c : T := ↑u.val
  let A := fun i ↦ c * a i
  have he : dotProduct (binaryEmbed s) A = c * dotProduct (binaryEmbed s) a := by
    simp only [dotProduct,A,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hx := (centeredRepr_mul_natAbs_le c _).trans (Nat.mul_le_mul
    ((centeredRepr_natCast_natAbs_le u.val).trans u.val_lt.le) h)
  have hh := (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add
    ((centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add hx (carries k s A))) (rem_bound k (c*z)))
  apply Nat.le_of_mul_le_mul_left _ (NeZero.pos D)
  rw [← embed_norm,map_sub,map_add,embed_mul,embed_upper]
  change (mag (c*z - remDigit k (c*z) -
    (embedDigit k (dotProduct (binaryEmbed s) (upperDigit k ∘ A)) + c * embedDigit k v))).natAbs ≤ _
  rw [embed_dot,he,mul_add,mul_add,mul_one,mul_comm D N]
  convert hh using 3
  ring

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
