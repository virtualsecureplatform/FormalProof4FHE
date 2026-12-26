import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRectanglePrediction

/-! # Circuit cost and simultaneous bit predictions from a single sensitive cell -/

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

namespace Rectangle

open Blur.Binary.Paired
local notation "Index" => Fin N × Fin N
local notation "Random" => Coin w₀
local notation "Tape" => (Index) → Random
local notation "Offset" => Edge k → Z
local notation "Mask" => Fin N → Z

local notation "Cells" => Finset (Index)
local notation "MatrixZ" => (Index) → Z

theorem readout_gates (hk : 1 ≤ k) (J : Polynomial ℕ) (f : (Tr) → Bool)
    (hf : Builds Src {f} (J.eval k)) (c v : Offset) (i : Fin N) (a : Bool) :
    Builds Src {readout k f c v i a} ((planBudget 0+J+1).eval k) := by
  have hr : radixSize k = 2^(upperLength k) := by
    unfold Disclosure.Selective.Counts.radixSize
    rw [Disclosure.Selective.Counts.high_width k hk]
    rfl
  let Y := query k c v i a
  have hh : Builds Src {f ∘ changeUpper k (fun _ ↦ Y)} ((planBudget 0+J).eval k) := by
    rw [Polynomial.eval_add]
    simpa only [pull,Set.image_singleton] using!
      (plan_gates k _ hr (u := carryMod k) (fun _ ↦ Y) 0
        (by rw [Polynomial.eval_zero]; exact flat_plan k _ _ _)).series
          (hf.subst (changeUpper k (fun _ ↦ Y)))
  rw [Polynomial.eval_add,Polynomial.eval_one]
  exact combine hh (Builds.constant _ a) (fun x y ↦ x == y)

attribute [local irreducible] success value

theorem predict (hk : 1 ≤ k) (J : Polynomial ℕ) (f : (Tr) → Bool)
    (hf : Builds Src {f} (J.eval k)) (p : Pairing k) (d b : ℕ) (L S : Cells)
    (h : sensitive k p f d b L S) (j : Index) (hj : j ∈ L) (hs : j ∉ S) :
    ∃ c : Offset, ∀ i : Fin N, ∃ a : Bool,
      let g := readout k f c (pulse k p j 1) i a
      Builds Src {g} ((planBudget 0+J+1).eval k) ∧
      1/2 + (1 / (limit L.card : ℝ))/2 < success k g d b i := by
  obtain ⟨t,_,r,hd⟩ := witness k p f d b L S h j hj hs
  let c := shift k p (retain k S (draw k r)) + pulse k p j t
  refine ⟨c,fun i ↦ ?_⟩
  have he := prediction_identity k f d b c (pulse k p j 1) i
  change _ < value k f d b c - value k f d b (c + pulse k p j 1) at hd
  by_cases ha : 1/2 + (1 / (limit L.card : ℝ))/2 <
      success k (readout k f c (pulse k p j 1) i true) d b i
  · exact ⟨true,readout_gates k hk J f hf _ _ _ _,ha⟩
  refine ⟨false,readout_gates k hk J f hf _ _ _ _,?_⟩
  linarith

end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
