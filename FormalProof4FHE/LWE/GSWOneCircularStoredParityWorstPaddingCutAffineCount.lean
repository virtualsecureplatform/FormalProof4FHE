import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAffineCoarse

/-! # Soundness of public low-row checks against a fixed false candidate -/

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

def lowFits (b : ℕ) (t : Secret k) (X : ShortRows k u) :=
  ∀ j, (mag ((X j).2 - dotProduct (binaryEmbed t) (X j).1)).natAbs ≤ b

theorem low_complete (A : PairMasks) (s : Secret k) (b : ℕ) (x : Edge k → Fin (2*b+1)) :
    lowFits k b s (carryView k A s (integerBox k b x)).1 := by
  intro j
  rw [low_is_lwe]
  simp only [add_sub_cancel_left]
  apply (centeredRepr_intCast_natAbs_le _).trans
  unfold integerBox
  have := (x j).isLt
  omega

theorem low_false_shift (A : PairMasks) (s t : Secret k) (i : Fin N) (hi : s i ≠ t i)
    (e : Edge k → ℤ) (j : Edge k) (z : Edge k → ZMod u) :
    let H : PairMasks := (fun a ↦ Pi.single i (if s i then z a else -z a),0)
    let X := (carryView k (A + H) s e).1 j
    let Y := (carryView k A s e).1 j
    X.2 - dotProduct (binaryEmbed t) X.1 =
      z j + (Y.2 - dotProduct (binaryEmbed t) Y.1) := by
  simp only [low_is_lwe,Prod.fst_add,Pi.add_apply,dotProduct_add,dotProduct_single]
  cases hs : s i <;> cases ht : t i <;> simp [binaryEmbed,hs,ht] at hi ⊢ <;> abel

set_option maxHeartbeats 500000 in
theorem low_false_count (b : ℕ) (hb : (2*b+1)*2 ≤ u) (y : Edge k → ZMod u) :
    (𝔼 z : Edge k → ZMod u, if ∀ j, (mag (z j + y j)).natAbs ≤ b then (1:ℝ) else 0) ≤ 1/2^E₀ := by
  let S := {z : Edge k → ZMod u // ∀ j, (mag (z j + y j)).natAbs ≤ b}
  let f : S → Edge k → Fin (2*b+1) := fun z j ↦
    ⟨(mag (z.val j + y j) + b).toNat,by have := z.property j; omega⟩
  have hf : Function.Injective f := by
    intro z v h
    apply Subtype.ext
    funext j
    have hm : mag (z.val j + y j) = mag (v.val j + y j) := by
      have ht := congrArg Fin.val (congrFun h j)
      simp only [f] at ht
      have := z.property j
      have := v.property j
      omega
    have ht := congrArg (Int.cast : ℤ → ZMod u) hm
    simpa only [LatticeCrypto.centeredRepr_eq_valMinAbs,ZMod.coe_valMinAbs,
      add_left_inj] using ht
  have hc := Fintype.card_le_of_injective f hf
  unfold S at hc
  rw [Fintype.card_subtype,Fintype.card_fun,Fintype.card_fin] at hc
  have hu := NeZero.pos u
  rw [Fintype.expect_eq_sum_div_card,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one,Fintype.card_fun,ZMod.card,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h := Nat.mul_le_mul_right (2^E₀) hc
  change _ * 2^E₀ ≤ (2*b+1)^E₀ * 2^E₀ at h
  rw [← mul_pow] at h
  exact_mod_cast h.trans (Nat.pow_le_pow_left hb E₀)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
