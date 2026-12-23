import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutScaleAverage

/-! # Reducing the modulus of masked pair products -/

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

abbrev ShortMasks (q : ℕ) := Edge k → Fin N → ZMod q
abbrev ShortRows (q : ℕ) := Edge k → (Fin N → ZMod q) × ZMod q

def shortRows (A : ShortMasks k q) (s : Secret k) (e : Edge k → ℤ) (u : ℕ) :
    ShortRows k q := fun j ↦ (A j, dotProduct (binaryEmbed s) (A j) +
      ((if s j.val.1 ∧ s j.val.2 then (u : ZMod q) else 0) + e j))

def extendRows (X : ShortRows k q) : System k :=
  fun j ↦ ((fun i ↦ ((X j).1 i).val), ((X j).2.val : ℕ))

def projectMasks (h : q ∣ D*D) (A : Coefficients k) : ShortMasks k q :=
  fun j i ↦ ZMod.castHom h (ZMod q) (A j i)

theorem project_average (h : q ∣ D*D) (F : ShortMasks k q → ℝ) :
    (𝔼 A, F (projectMasks k h A)) = 𝔼 B, F B := by
  have ha (B : ShortMasks k q) :
      (𝔼 A, F (projectMasks k h A + B)) = 𝔼 A, F (projectMasks k h A) := by
    let L : Coefficients k := fun j i ↦ ((B j i).val : ℕ)
    refine Fintype.expect_equiv (Equiv.addRight L) _ (fun A ↦ F (projectMasks k h A)) ?_
    intro A
    apply congrArg F
    funext j i
    change ZMod.castHom h (ZMod q) (A j i) + B j i =
      ZMod.castHom h (ZMod q) (A j i + ((B j i).val : ℕ))
    rw [map_add,map_natCast,ZMod.natCast_zmod_val]
  have hb (A : Coefficients k) : (𝔼 B, F (projectMasks k h A + B)) = 𝔼 B, F B :=
    Fintype.expect_equiv (Equiv.addLeft (projectMasks k h A)) _ _ (fun _ ↦ rfl)
  have hm : (𝔼 A, 𝔼 B, F (projectMasks k h A + B)) = 𝔼 B, F B := by
    simp only [hb,Finset.expect_const Finset.univ_nonempty]
  rw [Finset.expect_comm] at hm
  simpa only [ha,Finset.expect_const Finset.univ_nonempty] using hm

omit [NeZero q] in
theorem multiply_project (t : ℕ) (ht : t*q = D*D) (h : q ∣ D*D) (x : T) :
    (t:T) * ((ZMod.castHom h (ZMod q) x).val : ℕ) = (t:T) * x := by
  have hv : (ZMod.castHom h (ZMod q) x).val = x.val % q := by
    conv_lhs => arg 1; arg 2; rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast,ZMod.val_natCast]
  have hz : (t:T)*q = 0 := by rw [← Nat.cast_mul,ht,ZMod.natCast_self]
  have he : ((x.val % q : ℕ) : T) + q * ((x.val / q : ℕ) : T) = x := by
    rw [← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]
  rw [hv]
  exact (show (t:T) * ((x.val % q : ℕ) : T) = _ from by
    simpa only [mul_add,← mul_assoc,hz,zero_mul,add_zero] using congrArg ((t:T) * ·) he)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
