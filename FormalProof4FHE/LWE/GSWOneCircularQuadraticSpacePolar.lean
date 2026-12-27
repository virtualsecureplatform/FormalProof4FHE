import FormalProof4FHE.LWE.GSWOneCircularQuadraticSpaceDirections

/-! # A common shift for two fresh secrets conditional on their sum -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.QuadraticSpace
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)

open DifferencePrice (total)
open GSWBinaryRandomization (Monomial monomialValue)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => Bits (dimension k)
local notation "R" => ZMod (modulus k)
local notation "Vec" => Fin (dimension k) → ZMod (modulus k)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "b" => GSWOneCircular.weight k
local notation "mag" => LatticeCrypto.centeredRepr
local notation "tag" => shape (native k) (dimension k) (publicSamples k)
local notation "coef" => GSWMixedStoredView.weight (native k) (dimension k) (publicSamples k)
local notation "Mono" => Monomial (dimension k)

/-- A mask column determined by the sum of the two secrets. -/
def column (u : Vec) (a : R) : Mono → (Vec)
  | .zero => 0
  | .linear i => Pi.single i a
  | .quadratic i j => if i = j then Pi.single i a else
      Pi.single i (top k a * u j) + Pi.single j (top k a * u i)

def remnant (s : K) (a : R) : Mono → R
  | .quadratic i j => if i = j then 0 else tail k a * binaryEmbed s i * binaryEmbed s j
  | _ => 0

theorem small (s : K) (a : R) (m : Mono) :
    (mag (remnant k s a m)).natAbs ≤ 2*b := by
  have hz : (mag (0 : R)).natAbs ≤ 2*b := by
    simpa only [Nat.cast_zero] using (centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans
      (Nat.zero_le (2*b))
  cases m with
  | quadratic i j =>
    by_cases h : i = j
    · simpa only [remnant,ite_eq_left h] using hz
    cases hi : s i <;> cases hj : s j <;>
      simp only [remnant,ite_eq_right h,binaryEmbed,hi,hj,Bool.false_eq_true,ite_false,ite_true,
        mul_zero,mul_one] <;> first | exact hz | exact tail_bound k a
  | _ => exact hz

theorem polar (s r : K) (a : R) (m : Mono) :
    binaryEmbed s ⬝ᵥ column k (total k s r) a m + remnant k s a m =
      a * monomialValue m (binaryEmbed s) + top k a * select k (cross k s r) m := by
  cases m with
  | zero => simp [column,remnant,monomialValue,select]
  | linear i => simp [column,remnant,monomialValue,select,dotProduct_single,mul_comm]
  | quadratic i j =>
    by_cases h : i = j
    · subst j
      simp [column,remnant,monomialValue,select,dotProduct_single,binaryEmbed_idempotent,mul_comm]
    simp only [column,remnant,monomialValue,select,ite_eq_right h,dotProduct_add,
      dotProduct_single,cross_at,total,Pi.add_apply]
    have ha := decompose k a
    linear_combination (binaryEmbed s i * binaryEmbed s j : R) * ha

def shift (u : Vec) : Mask := Matrix.of fun i l ↦ column k u (coef l) (tag l) i

def error (s : K) : Body := fun l ↦ remnant k s (coef l) (tag l)

theorem error_bound (s : K) (l : Fin M) : (mag (error k s l)).natAbs ≤ 2*b :=
  small k s _ _

theorem shared (s r : K) :
    binaryEmbed s ᵥ* shift k (total k s r) + error k s = Q s + embed k (cross k s r) := by
  funext l
  exact polar k s r (coef l) (tag l)

theorem swapped (s r : K) :
    binaryEmbed r ᵥ* shift k (total k s r) + error k r = Q r + embed k (cross k s r) := by
  rw [cross_comm,show total k s r = total k r s from add_comm _ _]
  exact shared k r s

theorem square_at (s : K) (i j : Fin N) :
    square k s (min i j) (max i j) = binaryEmbed s i * binaryEmbed s j := by
  rcases le_total i j with h|h
  · rw [min_eq_left h,max_eq_right h]
    rfl
  rw [min_eq_right h,max_eq_left h]
  exact mul_comm _ _

theorem separate (s : K) (a : R) (m : Mono) :
    a * monomialValue m (binaryEmbed s) =
      binaryEmbed s ⬝ᵥ column k 0 a m + (top k a * select k (square k s) m +
        top k a * select k (square k s) m) + remnant k s a m := by
  cases m with
  | zero => simp [column,remnant,monomialValue,select]
  | linear i => simp [column,remnant,monomialValue,select,dotProduct_single,mul_comm]
  | quadratic i j =>
    by_cases h : i = j
    · subst j
      simp [column,remnant,monomialValue,select,dotProduct_single,binaryEmbed_idempotent,mul_comm]
    simp only [column,remnant,monomialValue,select,ite_eq_right h,dotProduct_add,
      dotProduct_single,square_at,Pi.zero_apply]
    have ha := decompose k a
    linear_combination -(binaryEmbed s i * binaryEmbed s j : R) * ha

/-- After subtracting the affine part, the signal is an even shift plus a small remainder. -/
theorem linear_part (s : K) :
    Q s = binaryEmbed s ᵥ* shift k 0 + embed k (square k s + square k s) + error k s := by
  rw [map_add]
  funext l
  exact separate k s (coef l) (tag l)

end

end FormalProof4FHE.LWE.GSWOneCircular.QuadraticSpace
