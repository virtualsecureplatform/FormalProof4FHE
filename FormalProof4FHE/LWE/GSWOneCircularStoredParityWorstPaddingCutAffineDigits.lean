import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAffineHard

/-! # Separating ordinary LWE into low rows and exact carries -/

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

def bareView (A : PairMasks) (s : Secret k) (e : Edge k → ℤ) : PairRows :=
  ((carryView k A s e).1, fun j ↦ (A.2 j, ((plainSum k (A.2 j) s +
    (plainSum k (A.1 j) s + e j) / (u:ℤ) : ℤ) : Z)))

def divideRows (u : ℕ) (X : ShortRows k q) : ShortRows k u × ShortRows k D :=
  (fun j ↦ ((fun i ↦ ((X j).1 i).val), ((X j).2.val : ℕ)),
   fun j ↦ ((fun i ↦ (((X j).1 i).val / u : ℕ)), ((X j).2.val / u : ℕ)))

omit [NeZero q] in
theorem divide_join (hq : q = u*D) (Y : PairRows) :
    divideRows k u (joinView k q Y) = Y := by
  have hv (x : ZMod u) (y : Z) : (joinResidues k q x y).val = x.val + u*y.val := by
    have ht : x.val + u*y.val < q := by
      rw [hq,add_comm]
      refine lt_of_lt_of_le (Nat.add_lt_add_left x.val_lt (u*y.val)) ?_
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ y.val_lt
    rw [joinResidues,← Nat.cast_mul,← Nat.cast_add,ZMod.val_natCast,Nat.mod_eq_of_lt ht]
  have hl (x : ZMod u) (y : Z) : ((x.val+u*y.val : ℕ) : ZMod u) = x := by
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,ZMod.natCast_zmod_val]
  have hh (x : ZMod u) (y : Z) : (((x.val+u*y.val)/u : ℕ) : Z) = y := by
    rw [Nat.add_mul_div_left _ _ (NeZero.pos u),Nat.div_eq_of_lt x.val_lt,zero_add,
      ZMod.natCast_zmod_val]
  simp only [divideRows,joinView,hv,hl,hh]

omit [NeZero q] in
theorem bare_join (hq : q = u*D) (A : PairMasks) (s : Secret k) (e : Edge k → ℤ) :
    joinView k q (bareView k A s e) = shortRows k (joinMasks k q A) s e 0 := by
  funext j
  apply Prod.ext
  · rfl
  simp only [joinView,bareView,carryView,shortRows,join_carry k hq,joined_dot]
  simp
  ring

def reduceRows (h : q ∣ D*D) (X : System k) : ShortRows k q :=
  fun j ↦ (fun i ↦ ZMod.castHom h (ZMod q) ((X j).1 i), ZMod.castHom h (ZMod q) (X j).2)

omit [NeZero q] in
theorem reduce_basic (h : q ∣ D*D) (A : Coefficients k) (s : Secret k) (e : Edge k → ℤ) :
    reduceRows k h (basicRows k A s (fun j ↦ (e j : T))) =
      shortRows k (projectMasks k h A) s e 0 := by
  funext j
  simp only [reduceRows,basicRows,shortRows,projectMasks,map_add,map_intCast,Nat.cast_zero,
    ite_self,zero_add,dotProduct,binaryEmbed,map_sum,map_mul,
    apply_ite (ZMod.castHom h (ZMod q)),map_one,map_zero]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
