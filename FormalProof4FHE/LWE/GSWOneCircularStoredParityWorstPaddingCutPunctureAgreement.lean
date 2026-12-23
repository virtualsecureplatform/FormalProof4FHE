import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPunctureHiding

/-! # One-bit agreement for arbitrary circuits on the punctured equations -/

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


abbrev BitReader := Secret k → System k → Bool

def compareBit (g : BitReader k) : BitProbe k := fun t a X ↦ g t X == a

noncomputable def bitAgreement (hk : 3 ≤ k) (r : Slots k) (σ : Order d k) (p : Fin (N-d))
    (f : System k → Secret k) (g : BitReader k) :=
  rowMean k hk r (fun s e A ↦ flag
    (g (knownPart k σ p (disclose k σ s)) (punctured k σ p A s e) =
      f (equations k A s e) (σ (.inr p))))

theorem comparison_gates (J : Polynomial ℕ) (g : BitReader k)
    (hg : ∀ t, Builds (systemWires k) {g t} (J.eval k)) (t : Secret k) (a : Bool) :
    Builds (systemWires k) {compareBit k g t a} ((J+1).eval k) := by
  rw [Polynomial.eval_add,Polynomial.eval_one]
  exact combine (hg t) (.constant _ a) (fun x y ↦ x == y)

theorem agreement_identity (hk : 3 ≤ k) (r : Slots k) (σ : Order d k) (p : Fin (N-d))
    (f : System k → Secret k) (g : BitReader k) :
    probeMean k hk r σ p (compareBit k g) (fun _ ↦ f) -
      probeMean k hk r σ p (swapBit k (compareBit k g)) (fun _ ↦ f) =
      2 * bitAgreement k hk r σ p f g - 1 := by
  have ho (F : System k → Bool) (X : System k) :
      outputValue k F X = if F X then 1 else 0 := by
    cases hx : F X <;> simp [outputValue,hx]
  have hh (x y : Bool) : ((if (x == y) = true then 1 else 0) : ℝ) -
      (if (x == !y) = true then 1 else 0) = 2 * flag (x = y) - 1 := by
    cases x <;> cases y <;> norm_num [flag]
  have hx (t : Secret k) (a : Bool) (X : System k) :
      outputValue k (compareBit k g t a) X - outputValue k (swapBit k (compareBit k g) t a) X =
        2 * flag (g t X = a) - 1 := by
    rw [ho,ho]
    exact hh (g t X) a
  simp only [probeMean,rowMean,← SquaredBias.expectation_sub,← Finset.expect_sub_distrib,hx]
  simp only [bitAgreement,rowMean,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,
    ← Finset.mul_expect,SquaredBias.expectation_sub,expectation_const,expectation_const_mul]

theorem bit_agreement_bound (hk : 3 ≤ k) (r : Slots k) (σ : Order d k) (p : Fin (N-d))
    (f : System k → Secret k) (g : BitReader k) :
    |2 * bitAgreement k hk r σ p f g - 1| ≤ equationRisk k f (narrowPrecision k) +
      (|punctureMean k hk r σ p (compareBit k g) -
      punctureMean k hk r σ p (swapBit k (compareBit k g))| + equationRisk k f (narrowPrecision k)) := by
  rw [← agreement_identity]
  refine (abs_sub_le _ _ _).trans (add_le_add (probe_distance k hk r σ p _ f) ?_)
  refine (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  rw [abs_sub_comm]
  exact probe_distance k hk r σ p _ f

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
