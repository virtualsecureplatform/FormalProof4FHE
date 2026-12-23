import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutShortPenalty

/-! # The cost of retaining only the leading square-root number of bits -/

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

def coarseUnit (i : ℕ) := 2^(i+2+Nat.sqrt i)

theorem carry_factor : carryMod k = rootRadius k * coarseUnit k := by
  unfold carryMod lowLength rootRadius coarseUnit
  rw [← pow_add]
  congr 1
  omega

theorem coarse_count (a : ℕ) (ha : 4*a*(N*N)*(2*N+3) ≤ rootRadius k) :
    4*a*E₀*(2*(N*coarseUnit k + rootRadius k)+1) ≤ carryMod k := by
  have hl : E₀ ≤ N*N := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (Fintype.card_le_of_injective (Subtype.val : Edge k → Fin N × Fin N) Subtype.val_injective)
  have hd : rootRadius k ≤ coarseUnit k := Nat.pow_le_pow_right (by decide) (by omega)
  have hp : 0 < coarseUnit k := by unfold coarseUnit; positivity
  have hr : 2*(N*coarseUnit k + rootRadius k)+1 ≤ (2*N+3)*coarseUnit k := by
    linarith only [hd,hp]
  rw [carry_factor]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ hl) hr).trans
    (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ ha)

theorem coarse_small (R : Polynomial ℕ) : ∀ᶠ i in atTop,
    ((R.eval i : ℕ):ℝ) * coarsePenalty i (carryMod i)
      (dimension i*coarseUnit i + rootRadius i) ≤ 1/2 := by
  filter_upwards [root_dominates (4*R*(size*size)*(2*size+3)),
    eventually_small (scaled (2*R) collision_small)] with i hi' he
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,size_eq] at hi'
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat] at he
  have hc := coarse_count i _ hi'
  have hp : (0:ℝ) < carryMod i := by unfold carryMod; positivity
  have hh : 4*((R.eval i : ℕ):ℝ)*Fintype.card (Edge i)*
      (2*((dimension i:ℝ)*coarseUnit i + rootRadius i)+1) ≤ carryMod i := by
    exact_mod_cast hc
  have hx : 4*((R.eval i : ℕ):ℝ)*Fintype.card (Edge i)*
      (2*((dimension i:ℝ)*coarseUnit i + rootRadius i)+1) / carryMod i ≤ 1 :=
    (div_le_one hp).mpr hh
  unfold coarsePenalty
  rw [Nat.cast_add,Nat.cast_mul]
  simp only [div_eq_mul_inv] at he hx ⊢
  linarith only [he,hx]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
