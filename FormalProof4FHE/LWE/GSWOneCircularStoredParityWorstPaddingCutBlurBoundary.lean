import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurSecurity

/-! # Counting the changes of a public high mask tag under one increment -/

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

variable {q : ℕ} [NeZero q]

variable {u : ℕ} [NeZero u]
local notation "PairMasks" => ShortMasks k u × ShortMasks k D
local notation "PairRows" => ShortRows k u × ShortRows k D

local notation "Tr" => ShortRows k (carryMod k) × ShortRows k D
local notation "Src" => carryWires k (carryMod k) (lowLength k) (upperLength k)


local notation "High" => ShortMasks k D
local notation "Rows" => ShortRows k D
local notation "Vec" => Fin m → Z

namespace Blur


def changes (tag : Z → ℕ) (x : Z) := tag (x+1) ≠ tag x

noncomputable def jump (tag : Z → ℕ) := 𝔼 x : Z, flag (changes k tag x)

def prefixTag (k : ℕ) (x : ZMod (radixSize k)) := x.val / 2^k

theorem prefix_jump (hk : 1 ≤ k) : jump k (prefixTag k) ≤ 1/(2:ℝ)^k := by
  let w := 2^k
  let v := 2^(k+2)
  have hw : 0 < w := by unfold w; positivity
  have hd : D = w*v := by
    unfold Disclosure.Selective.Counts.radixSize w v
    rw [Disclosure.Selective.Counts.high_width k hk,← pow_add]
    unfold scale
    congr 1
    omega
  let g := fun i : Fin v ↦ (((i.val+1)*w : ℕ) : Z) - 1
  have hs : (Finset.univ.filter (changes k (prefixTag k))) ⊆
      Finset.univ.image g := by
    intro x hx
    have hi : x.val / w < v :=
      (Nat.div_lt_iff_lt_mul hw).mpr (by rw [mul_comm,← hd]; exact x.val_lt)
    have hu := Nat.div_add_mod x.val w
    have hm := Nat.mod_lt x.val hw
    have he : x.val + 1 = (x.val / w + 1)*w := by
      rw [Nat.add_mul,one_mul,mul_comm (x.val / w)]
      by_contra hn
      have hb : x.val+1 < w*(x.val/w+1) := by rw [Nat.mul_add,mul_one]; omega
      have hr : x.val+1 < D := hb.trans_le ((Nat.mul_le_mul_left w hi).trans hd.ge)
      apply (Finset.mem_filter.mp hx).2
      change (x+1).val / w = x.val / w
      have hx' : (x+1).val = x.val + 1 := by
        simpa using (show ((↑(x.val+1) : Z)).val = x.val+1 by
          rw [ZMod.val_natCast,Nat.mod_eq_of_lt hr])
      rw [hx']
      apply Nat.le_antisymm
      · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hw).mpr (by rwa [mul_comm]))
      exact Nat.div_le_div_right (Nat.le_succ _)
    refine Finset.mem_image.mpr ⟨⟨x.val/w,hi⟩,Finset.mem_univ _,?_⟩
    change (↑((x.val/w+1)*w) : Z) - 1 = x
    rw [← he,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val,add_sub_cancel_right]
  unfold jump flag
  rw [Fintype.expect_eq_sum_div_card,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one,ZMod.card]
  refine le_trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr ((Finset.card_le_card hs).trans Finset.card_image_le)) (by positivity)) ?_
  rw [Finset.card_univ,Fintype.card_fin,hd,Nat.cast_mul]
  have hv : 0 < (v:ℝ) := by unfold v; positivity
  unfold w
  push_cast
  field_simp
  exact le_rfl

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
