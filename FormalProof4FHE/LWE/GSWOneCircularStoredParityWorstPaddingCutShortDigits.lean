import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutShortLoss

/-! # Independent masks for the ordinary LWE and hint digits -/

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

def joinResidues (q : ℕ) (a : ZMod u) (b : Z) : ZMod q :=
  (a.val : ZMod q) + (u:ZMod q) * (b.val : ZMod q)

def joinMasks (q : ℕ) (A : ShortMasks k u × ShortMasks k D) : ShortMasks k q :=
  fun j i ↦ joinResidues k q (A.1 j i) (A.2 j i)

theorem join_bijective (hq : q = u*D) : Function.Bijective (joinMasks k (u := u) q) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro A
    refine ⟨(fun j i ↦ ((A j i).val : ℕ),fun j i ↦ ((A j i).val / u : ℕ)),?_⟩
    funext j i
    have ht := (Nat.div_lt_iff_lt_mul (NeZero.pos u)).mpr
      (show (A j i).val < D*u from (A j i).val_lt.trans_eq (hq.trans (Nat.mul_comm _ _)))
    simp only [joinMasks,joinResidues,ZMod.val_natCast,Nat.mod_eq_of_lt ht,
      ← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]
  simp only [ShortMasks,Fintype.card_prod,Fintype.card_fun,ZMod.card,hq,mul_pow]

omit [NeZero q] in
theorem join_carry (hq : q = u*D) (z y : ℤ) :
    joinResidues k q (z : ZMod u) ((y + z / (u:ℤ) : ℤ) : Z) =
      (z:ZMod q) + (u:ZMod q)*(y:ZMod q) := by
  let a := y + z / (u:ℤ)
  have hz : (u:ZMod q) * D = 0 := by rw [← Nat.cast_mul,← hq,ZMod.natCast_self]
  have he : ((z : ZMod u).val : ℤ) + (u:ℤ)*((a : Z).val : ℤ) =
      z + (u:ℤ)*y - (u:ℤ)*D*(a / (D:ℤ)) := by
    rw [ZMod.val_intCast,ZMod.val_intCast,Int.emod_def z,Int.emod_def a]
    unfold a
    ring
  have hc := congrArg (Int.cast : ℤ → ZMod q) he
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_sub,hz,
    zero_mul,sub_zero] at hc
  exact hc

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
