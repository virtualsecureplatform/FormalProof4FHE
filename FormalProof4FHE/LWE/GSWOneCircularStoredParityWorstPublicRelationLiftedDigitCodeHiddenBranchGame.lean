import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenBranchChance

/-! # A simultaneous prefix criterion for the actual fresh GSW game -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

open Disclosure.Selective
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Lossy (noise)
open LeftoverHash
local notation "D" => size k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Y" => Fin D → R
local notation "Key" => CType × (Fin D → R)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "L" => Prod.fst (Correction.Affine.genuine k)
attribute [local instance] response_dim



local notation "Q" => (Fintype.card (Y) : ℝ)
local notation "matrices" => ($ᵗ CType)
local notation "Label" => Fin (capacity k)


local notation "SpaceV" => EuclideanSpace ℝ (Secret k)
local notation "Dcard" => (Fintype.card (Secret k) : ℝ)

open Triangle.FreeMask.Extract.Row (pivot change undo act inverse adjacent)
local notation "targets" => ($ᵗ (Fin D → R))

open Correction.Affine.Digits.Feedback (Plan delta)
open FormalProof4FHE.BlockBinary

open Correction.Affine.Rigidity.Public.Rows.Projection
open LatticeCrypto TFHE.NoiseBounds
local notation "V" => Fin N → R
local notation "U" => Fin (size k - 1)
local notation "A0" => Matrix U (Fin N) R
local notation "Challenge" => A0 × (Fin N → R)
local notation "chi" => RecursiveQuadraticParameters.narrow k
local notation "smallErr" => ProbComp.sampleIID N chi
local notation "smallLWE" => binary (size k - 1) N chi
local notation "blanks" => ($ᵗ (Fin N → R))

local notation "Rtail" => (U → R)
local notation "Qt" => (Fintype.card Rtail : ℝ)
variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k))

local notation "halfN" => scale k ^ 5
local notation "Stages" => Fin (scale k ^ 5 - 2*k + 1)

local notation "ordP" => orderedPlan k
local notation "baseCount" => halfN - k
local notation "treeMass" => coreMass k j (prefixSet k) (nextBits k) k ordP
variable (g : MatrixReader k)
open Lift.Full.Leakage.Slice.Cycle (scaled)
open Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Dominance.MarginSample (precision)

theorem circular_iff_branching (hl : Hard shorter)
    (sets : ∀ i, Fin (dimension i) → Finset (Fin (dimension i)))
    (hj : ∀ i a, a ∉ sets i a)
    (hs : ∀ i a, (sets i a).card + depth i ≤ scale i ^ 5) (r : ℕ → ℕ) :
    Circular ↔ ∀ (B : Polynomial ℕ) (G : ∀ i, MatrixReader i), (∀ i, Reads i (G i) (B.eval i)) →
      ∀ (l : ∀ i, Fin (dimension i)) (d : ℕ), negligible (fun i ↦ ENNReal.ofReal
        (branchingChance i (sets i (l i)) (l i) (G i) (precision d i) (precision (r d) i))) := by
  rw [half_spread hl orderedPlan sets hj hs r]
  constructor
  · intro h B G hg l d
    exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal
      (branching_le i _ _ _ _ _)) (h B G hg l d)
  intro h B G hg l d
  let X : Polynomial ℕ := Polynomial.X
  have hloss := scaled (2*(X+1)^(d+1)) (scaled ((X+1)^5+1) tag_loss_small)
  refine negligible_of_le ?_ (negligible_ofReal_add (h B G hg l d) hloss)
  intro i
  apply ENNReal.ofReal_le_ofReal
  simp only [X,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one,Nat.cast_pow,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,precision]
  have ht := branching_bound i _ _ (G i) (hj i (l i)) (hs i (l i))
    (((i:ℝ)+1)^(d+1)) (1 / ((i:ℝ)+1)^(r d+1)) (by positivity)
  simpa only [scale,Nat.cast_add,Nat.cast_pow,Nat.cast_one] using ht

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
