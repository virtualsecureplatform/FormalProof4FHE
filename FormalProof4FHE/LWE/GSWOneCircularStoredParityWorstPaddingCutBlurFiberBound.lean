import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurFiberCenter

/-! # Security of centered pair shifts for each fixed exterior -/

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




namespace Blur.Binary.Paired

local notation "ww" => ((width k - cutoff k) + (width k - cutoff k))
local notation "Row" => Fin N → T
local notation "Rows" => ShortRows k D
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

namespace Fiber

theorem upper (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (p : Pairing i) (v c : Secret i)
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        p.left.card = Amplify.dim i → mixed i p v →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        score i p v c f (coarseUnit i) (rootRadius i) ≤ density f + ε i := by
  obtain ⟨ε,hε,h⟩ := coarse_bound hl 0 J
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi' p v c f hp hv hf
  rw [model]
  exact hi' p v _ f hp (nonzero i p v hv hp)
    (by rw [Polynomial.eval_zero]; exact flat_plan i _ _ _) hf

theorem secure (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (p : Pairing i) (v c : Secret i)
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        p.left.card = Amplify.dim i → mixed i p v →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        |score i p v c f (coarseUnit i) (rootRadius i) - density f| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := upper hl (J+1)
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi' p v c f hp hv hf
  have ha := hi' p v c f hp hv (hf.budget
    (by rw [Polynomial.eval_add]; exact Nat.le_add_right _ _))
  have hn := hi' p v c (fun X ↦ !(f X)) hp hv (by
    rw [Polynomial.eval_add,Polynomial.eval_one]
    exact combine hf (Builds.constant _ false) (fun x _ ↦ !x))
  have hh (x : Bool) : flag ((!x) = true) + flag (x = true) = 1 := by
    cases x <;> simp [flag]
  have hc : score i p v c (fun X ↦ !(f X)) (coarseUnit i) (rootRadius i) +
      score i p v c f (coarseUnit i) (rootRadius i) = 1 := by
    simp only [score,← Finset.expect_add_distrib,hh,Finset.expect_const Finset.univ_nonempty]
  exact abs_le.mpr ⟨by linarith only [hc,hn,density_not f],by linarith only [ha]⟩

end Fiber
end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
