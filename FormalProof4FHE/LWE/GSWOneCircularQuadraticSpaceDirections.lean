import FormalProof4FHE.LWE.GSWOneCircularResponseRankRecover

/-! # Linked shifts of the high gadget levels for each unordered pair -/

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
local notation "K" => Bits (dimension k)
local notation "R" => ZMod (modulus k)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "b" => GSWOneCircular.weight k
local notation "mag" => LatticeCrypto.centeredRepr
local notation "tag" => shape (native k) (dimension k) (publicSamples k)
local notation "coef" => GSWMixedStoredView.weight (native k) (dimension k) (publicSamples k)
local notation "Mono" => Monomial (dimension k)
local notation "Slot" => Matrix (Fin (dimension k)) (Fin (dimension k)) (ZMod (modulus k))

def top (a : R) : R := ↑(b * (a.val / (2*b)))

def tail (a : R) : R := ↑(a.val % (2*b))

theorem decompose (a : R) : top k a + top k a + tail k a = a := by
  rw [top,tail,← Nat.cast_add,← Nat.cast_add,← two_mul,← mul_assoc,Nat.div_add_mod,
    ZMod.natCast_zmod_val]

theorem tail_bound (a : R) : (mag (tail k a)).natAbs ≤ 2*b := by
  have hp : 0 < b := by unfold GSWOneCircular.weight; positivity
  exact (centeredRepr_natCast_natAbs_le _).trans (Nat.mod_lt _ (by positivity : 0 < 2*b)).le

def select (Z : Slot) : Mono → R
  | .quadratic i j => if i = j then 0 else Z (min i j) (max i j)
  | _ => 0

/-- Repeat the same shift at every occurrence of a pair, with the appropriate gadget weight. -/
def embed : (Slot) →+ (Body) where
  toFun Z l := top k (coef l) * select k Z (tag l)
  map_zero' := by
    funext l
    cases tag l <;> simp [select]
  map_add' X Y := by
    funext l
    simp only [Pi.add_apply]
    cases tag l with
    | quadratic i j =>
      by_cases h : i = j <;> simp [select,h,mul_add]
    | _ => simp [select]

def square (s : K) : Slot := Matrix.of fun i j ↦ binaryEmbed s i * binaryEmbed s j

def cross (s r : K) : Slot :=
  Matrix.of fun i j ↦ binaryEmbed s i * binaryEmbed r j + binaryEmbed s j * binaryEmbed r i

theorem cross_comm (s r : K) : cross k s r = cross k r s := by
  ext i j
  simp only [cross,Matrix.of_apply]
  ring

theorem self_cross (s : K) : cross k s s = square k s + square k s := by
  ext i j
  simp only [cross,square,Matrix.of_apply,Matrix.add_apply]
  ring

theorem cross_at (s r : K) (i j : Fin N) :
    cross k s r (min i j) (max i j) =
      binaryEmbed s i * binaryEmbed r j + binaryEmbed s j * binaryEmbed r i := by
  rcases le_total i j with h|h
  · rw [min_eq_left h,max_eq_right h]
    rfl
  rw [min_eq_right h,max_eq_left h]
  exact add_comm _ _

end

end FormalProof4FHE.LWE.GSWOneCircular.QuadraticSpace
