import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutGeometricLaw

/-! # Two-sided security under geometric noise with arbitrary fixed center -/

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




namespace Geometric

open Quarter (clique)
local notation "Rows" => ShortRows k D
local notation "w₀" => (width k - cutoff k)
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)
local notation "Random" => Coin w₀
local notation "Tape" => Edge k → Random
local notation "Offset" => Edge k → Z

theorem upper (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i))) (S : Finset (Edge i)) (h : Edge i → ZMod (radixSize i))
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = Amplify.dim i → clique i U ⊆ S →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        rate i f (coarseUnit i) (rootRadius i) S h ≤ density f + ε i := by
  obtain ⟨ε,hε,h⟩ := outer_coarse_upper_of_bound (Amplify.amplified hl) 0 J
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi' U S e f hu hs hf
  rw [law i U S hs]
  apply Finset.expect_le Finset.univ_nonempty
  intro r _
  have hb := hi' U (fun t _ ↦ table i U S e r t) (fun _ ↦ f) hu
    (by rw [Polynomial.eval_zero]; exact fun _ ↦ flat_plan i _ _ _) (fun _ ↦ hf)
  simpa only [outerDensity,Finset.expect_const Finset.univ_nonempty] using hb

theorem secure (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i))) (S : Finset (Edge i)) (h : Edge i → ZMod (radixSize i))
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = Amplify.dim i → clique i U ⊆ S →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        |rate i f (coarseUnit i) (rootRadius i) S h - density f| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := upper hl (J+1)
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi' U S e f hu hs hf
  have ha := hi' U S e f hu hs (hf.budget
    (by rw [Polynomial.eval_add]; exact Nat.le_add_right _ _))
  have hn := hi' U S e (fun X ↦ !(f X)) hu hs (by
    rw [Polynomial.eval_add,Polynomial.eval_one]
    exact combine hf (Builds.constant _ false) (fun x _ ↦ !x))
  have hh (x : Bool) : flag ((!x) = true) + flag (x = true) = 1 := by
    cases x <;> simp [flag]
  have hc : rate i (fun X ↦ !(f X)) (coarseUnit i) (rootRadius i) S e +
      rate i f (coarseUnit i) (rootRadius i) S e = 1 := by
    simp only [rate,value,← Finset.expect_add_distrib,hh,Finset.expect_const Finset.univ_nonempty]
  exact abs_le.mpr ⟨by linarith only [hc,hn,density_not f],by linarith only [ha]⟩

end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
