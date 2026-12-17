import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutShortHints

/-! # Replacing the carry by a deterministic function of coarse masks -/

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

def coarseSum (d : ℕ) (a : Fin N → ZMod u) (s : Secret k) : ℤ :=
  ∑ i, if s i then ((d*((a i).val / d) : ℕ) : ℤ) else 0

def coarseView (d : ℕ) (A : ShortMasks k u × ShortMasks k D) (s : Secret k)
    (e : Edge k → ℤ) : ShortRows k u × ShortRows k D :=
  ((carryView k A s e).1, fun j ↦ (A.2 j, ((plainSum k (A.2 j) s +
    (if s j.val.1 ∧ s j.val.2 then 1 else 0) +
    coarseSum k d (A.1 j) s / (u:ℤ) : ℤ) : Z)))

def carryBorder (r : ℕ) (A : ShortMasks k u × ShortMasks k D) (s : Secret k) :=
  ∃ (j : Edge k) (i : Fin (2*r+1)), (plainSum k (A.1 j) s : ZMod u) =
    (i.val : ZMod u) - r

omit [NeZero u] in
theorem coarse_bounds (d : ℕ) (hd : 0 < d) (a : Fin N → ZMod u) (s : Secret k) :
    0 ≤ plainSum k a s - coarseSum k d a s ∧
    plainSum k a s - coarseSum k d a s ≤ ((N*d : ℕ) : ℤ) := by
  unfold plainSum coarseSum
  rw [← Finset.sum_sub_distrib]
  constructor
  · apply Finset.sum_nonneg
    intro i _
    have h := Nat.mul_div_le (a i).val d
    split <;> omega
  refine le_trans (b := ∑ _ : Fin N, (d:ℤ)) (Finset.sum_le_sum ?_) (by simp)
  intro i _
  have h := Nat.mod_add_div (a i).val d
  have hl := Nat.mod_lt (a i).val hd
  split <;> omega

theorem stable_quotient (z w : ℤ) (r : ℕ)
    (h : ∀ i : Fin (2*r+1), (z : ZMod u) ≠ (i.val : ZMod u) - r)
    (hw : z-r ≤ w ∧ w ≤ z+r) : w / (u:ℤ) = z / (u:ℤ) := by
  have hu : (0:ℤ) < u := by exact_mod_cast NeZero.pos u
  have hf (a : ℤ) (ha : (a:ZMod u) = z) (hl : -(r:ℤ) ≤ a) (hr : a ≤ r) : False := by
    let i : Fin (2*r+1) := ⟨(a+r).toNat,by omega⟩
    apply h i
    have he : a = (i.val:ℤ) - r := by unfold i; simp; omega
    rw [← ha,he,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  have hm : ((z % u : ℤ) : ZMod u) = z := by
    rw [Int.emod_def,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
      zero_mul,sub_zero]
  have h₁ := Int.emod_nonneg z hu.ne'
  have h₂ := Int.emod_lt_of_pos z hu
  have h₃ : (r:ℤ) < z % u := lt_of_not_ge (hf _ hm (by omega))
  have h₄ : z % u < (u:ℤ) - r := by
    by_contra! hn
    exact hf (z % u - u) (by rw [Int.cast_sub,hm,Int.cast_natCast,ZMod.natCast_self,sub_zero])
      (by omega) (by omega)
  rw [Int.ediv_eq_iff_of_pos hu,mul_comm (z / (u:ℤ))]
  have := Int.emod_add_mul_ediv z u
  omega

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
