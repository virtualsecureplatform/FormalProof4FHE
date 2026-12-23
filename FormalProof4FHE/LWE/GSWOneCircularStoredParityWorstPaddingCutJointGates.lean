import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointTail

/-! # Polynomial-size tests for the number of matching or differing answers -/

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


open Tangent.Clique.Direct.Flip.Original (size size_eq)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (constant adder)
open IntervalCover.Circuit.Gates.Validation (select threshold)

def hitTest (P : Finset (Fin N)) (g : System k → Secret k) (c : Bool) (t : ℕ) : JointTest k :=
  fun s X ↦ decide (t ≤ hitCount k P s (fun i ↦ g X i ^^ c))

noncomputable def hitBudget (J : Polynomial ℕ) :=
  let w := (Polynomial.X+1)^2
  size * (w*((J+0+1)+0+1) + w*(4*w+2)) + w

theorem hit_room : ∀ᶠ i in atTop, dimension i < modulus i := by
  filter_upwards [eventually_polynomial_lt size] with i hi'
  rw [size_eq] at hi'
  refine hi'.trans_le ?_
  unfold modulus scale
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem hit_word (P : Finset (Fin N)) (s y : Secret k) (h : N < Q₀) :
    (∑ i ∈ P, if decide (s i = y i) then (1:ZMod Q₀) else 0).val = hitCount k P s y := by
  have hp := Finset.card_le_univ P
  rw [Fintype.card_fin] at hp
  have ht : hitCount k P s y ≤ P.card := by
    simp only [hitCount,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    exact Finset.card_filter_le _ _
  have hc : (↑(hitCount k P s y) : ZMod Q₀) =
      ∑ i ∈ P, if decide (s i = y i) then (1:ZMod Q₀) else 0 := by
    simp [hitCount]
  rw [← hc,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 600000 in
theorem hit_gates (P : Finset (Fin N)) (g : System k → Secret k) (c : Bool) (t : ℕ)
    (J : Polynomial ℕ) (hg : ∀ o, Builds (systemWires k) {fun X ↦ g X o} (J.eval k))
    (hk : N < Q₀) (s : Secret k) :
    Builds (systemWires k) {hitTest k P g c t s} ((hitBudget J).eval k) := by
  have hq : Q₀ = 2^((k+1)^2) := by unfold modulus; rfl
  have h (i : Fin N) := combine (hg i) (Builds.constant (systemWires k) (s i))
    (fun a b ↦ decide (b = (a ^^ c)))
  have hv := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq _
    (fun i ↦ IntervalCover.Circuit.Gates.Validation.select (h i) (constant (1:ZMod Q₀))) P
  have ht := IntervalCover.Circuit.Gates.Validation.threshold hq hv t
  have hp := Finset.card_le_univ P
  rw [Fintype.card_fin] at hp
  have he : hitTest k P g c t s = fun X ↦ decide
      (t ≤ (∑ i ∈ P, if decide (s i = (g X i ^^ c)) then (1:ZMod Q₀) else 0).val) := by
    funext X
    rw [hit_word k P s (fun i ↦ g X i ^^ c) hk]
    rfl
  rw [he]
  simp only [hitBudget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_zero,Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_X,size_eq]
  exact ht.budget (Nat.add_le_add (Nat.mul_le_mul_right _ hp) le_rfl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
