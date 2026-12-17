import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRoundDigits

/-! # Bounding the boundary probability in a uniform low digit -/

open OracleComp Matrix Filter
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
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix.Roll.Wet.Public.Rounded

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)


local notation "r" => radius l
local notation "B" => (radius l * radius l)
local notation "U" => ZMod (radius l * radius l)
attribute [local instance] base


theorem zero_safe (hl : 1 ≤ l) : ¬boundary (0:R) := by
  have hr : 4 ≤ r := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 2 ≤ scale l by unfold scale; omega)
  have hb : r+r < B := by nlinarith
  have hq := Nat.le_of_dvd (NeZero.pos (modulus l)) (divides hl)
  have ht : r < B := by omega
  unfold boundary
  rw [zero_add,ZMod.val_natCast_of_lt (ht.trans_le hq),Nat.mod_eq_of_lt ht]
  omega

theorem close_zero (hl : 1 ≤ l) (x : R) (hx : boundary x) :
    (mag (low hl (x+(r:R)))).natAbs ≤ r := by
  let u := low hl (x+(r:R))
  have hu : u.val < r ∨ B ≤ u.val + r := by
    simpa only [u,low_val,boundary] using hx
  change (mag u).natAbs ≤ _
  rcases hu with h|h
  · simpa only [ZMod.natCast_zmod_val] using
      (centeredRepr_natCast_natAbs_le (q := B) u.val).trans h.le
  have he' : (↑((u.val:ℤ) - (B:ℤ)) : U) = u := by
    rw [Int.cast_sub,Int.cast_natCast,← Nat.cast_mul,Int.cast_natCast,ZMod.natCast_self,sub_zero,ZMod.natCast_zmod_val]
  have ht : ((u.val:ℤ) - (B:ℤ)).natAbs ≤ r := by have := u.val_lt; omega
  simpa only [he'] using (centeredRepr_intCast_natAbs_le (q := B) _).trans ht

theorem window (x : U) :
    (𝔼 y : U, flag ((mag (x+y)).natAbs ≤ r)) ≤ 3*(1/2:ℝ)^l := by
  have he : (𝔼 y : U, flag ((mag (x+y)).natAbs ≤ r)) =
      𝔼 y : U, flag ((mag (y-0)).natAbs ≤ r) := by
    apply Fintype.expect_equiv (Equiv.addLeft x)
    simp
  rw [he,Fintype.expect_eq_sum_div_card,ZMod.card]
  have hc := GSWQuadraticPreimageRowSupport.card_verification_window_le r (0:U)
  rw [Fintype.card_subtype] at hc
  have hf (i : U) : flag ((mag (i-0)).natAbs ≤ r) = if (mag (i-0)).natAbs ≤ r then (1:ℝ) else 0 := by simp [flag]
  simp only [hf]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r from Nat.succ_le_of_lt (by unfold radius; positivity))
  refine (div_le_div_of_nonneg_right
    (show _ ≤ 2*(r:ℝ)+1 by exact_mod_cast hc) (Nat.cast_nonneg _)).trans ?_
  rw [Nat.cast_mul]
  refine le_trans (b := 3 / (r:ℝ)) ?_ ?_
  · field_simp
    linarith
  rw [radius,scale,Nat.cast_pow,Nat.cast_ofNat,pow_succ,div_pow,one_pow]
  field_simp
  norm_num

end Mini.Remix.Roll.Wet.Public.Rounded

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
