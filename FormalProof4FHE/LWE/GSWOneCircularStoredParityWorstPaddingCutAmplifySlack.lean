import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAmplifyShift

/-! # Total loss for the expanded batch at fixed parameters -/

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

local notation "Tr" => ShortRows k (carryMod k) × ShortRows k D
local notation "Src" => carryWires k (carryMod k) (lowLength k) (upperLength k)



namespace Amplify
open Mini.Remix
variable {ℓ : ℕ}
local notation "ww" => ((width k - cutoff k)+(width k - cutoff k))
local notation "R" => ZMod (modulus ℓ)
local notation "M" => (count ℓ + count ℓ)
local notation "Big" => BatchTranscript R N M
local notation "Pads" => Masks (modulus ℓ) N M
local notation "Err" => Fin M → R
local notation "Full" => BatchTranscript R N E₀
local notation "Tape" => Recycle.Coins M E₀
local notation "slot" => Fintype.equivFin (Edge k)
local notation "Vec" => Recycle.Vec (modulus ℓ) N
local notation "Col" => Recycle.Col (modulus ℓ) N
local notation "wide" => width ℓ
local notation "raw" => batch (modulus ℓ) N M (width ℓ)
local notation "Thin" => ProbComp.sampleIID M (narrow ℓ)
local notation "noise" => fun (b : ℕ) (x : Edge k → Fin (2*b+1)) (j : Edge k) ↦ (integerBox k b x j : T)

noncomputable def slack (i : ℕ) := (((rowPolynomial+rowPolynomial).eval i:ℕ):ℝ) * boxSlack i

theorem slack_small : negligible (fun i ↦ ENNReal.ofReal (slack i)) :=
  scaled (rowPolynomial+rowPolynomial) box_slack_small

theorem toll_le (h : ℓ ≤ k) : toll k (rootRadius k) (radius ℓ) ≤ slack k := by
  have hc := poly_mono rowPolynomial h
  rw [rowPolynomial_eval,rowPolynomial_eval] at hc
  have he : narrowPrecision ℓ ≤ narrowPrecision k := by unfold narrowPrecision scale; gcongr
  have ht : radius ℓ ≤ (count k+count k)*narrowPrecision k :=
    Nat.mul_le_mul (Nat.add_le_add hc hc) he
  refine le_trans (b := toll k (rootRadius k) ((count k+count k)*narrowPrecision k)) ?_ ?_
  · unfold toll
    gcongr
  rw [slack,Polynomial.eval_add,rowPolynomial_eval,toll,boxSlack,Nat.cast_mul]
  exact le_of_eq (by ring)

variable (hw : (width k - cutoff k)+(width k - cutoff k) ≤ width ℓ)

theorem estimate (σ : Order d k) (F : JointTest k) (r : ℕ) (δ : ℝ)
    (h : ∀ (c : Tape) (y : Edge k → Fin (2*(r+radius ℓ)+1)),
      |actual k hw c σ (query k σ F (r+radius ℓ) y) -
       random k hw c d (query k σ F (r+radius ℓ) y)| ≤ δ) :
    disclosedAccept k (inside k σ) F r ≤ outerDensity k (inside k σ) F +
      (fullLoss k ℓ + δ + toll k r (radius ℓ) + maskLoss k ℓ) := by
  have hh (y : Edge k → Fin (2*(r+radius ℓ)+1)) :
      (𝔼 c : Tape, actual k hw c σ (query k σ F (r+radius ℓ) y)) ≤
      outerDensity k (inside k σ) F + fullLoss k ℓ + δ := by
    have he := Finset.expect_le_expect (s := Finset.univ) (fun c _ ↦
      sub_le_iff_le_add'.mp (abs_le.mp (h c y)).2)
    rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] at he
    exact he.trans (add_le_add (compare_random k hw σ F _ y) le_rfl)
  have hu := compare_real k hw σ F r
  rw [Finset.expect_comm] at hu
  rw [← add_assoc,← add_assoc,← add_assoc]
  exact hu.trans (add_le_add (add_le_add (Finset.expect_le Finset.univ_nonempty
    (fun y _ ↦ hh y)) le_rfl) le_rfl)

end Amplify

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
