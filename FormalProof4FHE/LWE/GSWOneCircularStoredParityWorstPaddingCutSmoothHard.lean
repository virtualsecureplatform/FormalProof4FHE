import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSmoothMean

/-! # Hardness with uniform interval errors and arbitrary bounded shifts -/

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

theorem smoothed_nonneg (r : ℕ) (S : Finset (Fin N)) (g : System k → Secret k)
    (z : Displacement k) : 0 ≤ smoothedRate k r S g z := by
  unfold smoothedRate expectation
  apply Finset.sum_nonneg
  intro s _
  apply mul_nonneg ENNReal.toReal_nonneg
  apply Finset.expect_nonneg
  intro A _
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg ENNReal.toReal_nonneg
  dsimp only [mismatch,flag]
  split <;> norm_num

theorem smoothed_hard {dim : ℕ → ℕ} (hl : Hard dim) (K : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (r b : ℕ) (S : Finset (Fin (dimension i))) (g : System i → Secret i)
        (z : Displacement i), 0 < dim i → 2*dim i ≤ S.card →
        2*Fintype.card (Edge i)*(narrowPrecision i+b) ≤ r → smallMove i b z →
        (∀ o, Builds (systemWires i) {fun X ↦ g X o} (K.eval i)) →
        smoothedRate i r S g z ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := translated_concentration hl K
  refine ⟨_,scaled 2 hε,?_⟩
  filter_upwards [h,eventually_ge_atTop 3] with i hi' hk
  intro r b S g z hd hs hr hz hg
  obtain ⟨a⟩ := slots_exist i
  rw [Polynomial.eval_ofNat,Nat.cast_ofNat]
  have hu := mul_le_mul_of_nonneg_right (box_share i r _ hr) (smoothed_nonneg i r S g z)
  rw [one_mul,mul_assoc] at hu
  refine hu.trans (mul_le_mul_of_nonneg_left ((smooth_transfer i hk a r b S g z hz).trans ?_)
    (by norm_num))
  refine le_trans ?_ (expectation_const (boxLaw i (r+(narrowPrecision i+b))) (ε i)).le
  exact Span.mono_E _ (fun x ↦ hi' hk a S g (unpackBox i x) hd hs hg)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

noncomputable def smoothRadius (B : Polynomial ℕ) :=
  2 * (size*size) * ((Polynomial.X+1)^4 + B)

theorem radius_fits (B : Polynomial ℕ) :
    2*E₀*(narrowPrecision k+B.eval k) ≤ (smoothRadius B).eval k := by
  have he : E₀ ≤ N*N := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (Fintype.card_le_of_injective (Subtype.val : Edge k → Fin N × Fin N) Subtype.val_injective)
  simp only [smoothRadius,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,size_eq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
