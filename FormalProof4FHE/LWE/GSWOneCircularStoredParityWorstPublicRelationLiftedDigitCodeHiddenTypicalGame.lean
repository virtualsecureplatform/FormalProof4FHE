import FormalProof4FHE.LWE.GSWOneCircularSwitchMarginSample
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenTypical

/-! # Unweighted dense recovery on ordinary draws is equivalent to fresh circular security -/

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
open Lift.Full.Leakage.Slice.Cycle (scaled)
open Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Dominance.MarginSample (precision)

theorem dense_equivalent
    (sets : ∀ i, Finset (Fin (dimension i))) (l : ∀ i, Fin (dimension i))
    (hj : ∀ i, l i ∉ sets i)
    (hs : ∀ᶠ i in Filter.atTop, (sets i).card + depth i + i ≤ dimension i)
    (plan : ∀ i, Plan i) (G : ∀ i, MatrixReader i) :
    negligible (fun i ↦ ENNReal.ofReal (hiddenLoad i (sets i) (l i) (plan i) (G i))) ↔
      ∀ d : ℕ, negligible (fun i ↦ ENNReal.ofReal
        (denseChance i (sets i) (l i) (plan i) (G i) (precision d i))) := by
  constructor
  · intro h d
    refine negligible_of_le ?_ (scaled ((Polynomial.X+1)^(d+1)) h)
    intro i
    apply ENNReal.ofReal_le_ofReal
    simp only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
      Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    exact dense_lower i _ _ _ _ _ (by positivity)
  intro h
  apply Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Dominance.MarginSample.decay
  intro d
  refine ⟨_,negligible_ofReal_add (h d) (scaled 12 (variance_small sets hs)),?_⟩
  apply Filter.Eventually.of_forall
  intro i
  simp only [Polynomial.eval_ofNat,Nat.cast_ofNat]
  have hp : 0 ≤ precision d i := by unfold precision; positivity
  exact (dense_upper i _ _ (hj i) (plan i) (G i) _ hp).trans
    (add_le_add le_rfl (by linarith))

theorem circular_iff_dense_chance (hl : Hard shorter) (plan : ∀ i, Plan i)
    (sets : ∀ i, Fin (dimension i) → Finset (Fin (dimension i)))
    (hj : ∀ i a, a ∉ sets i a)
    (hs : ∀ᶠ i in Filter.atTop, ∀ a, (sets i a).card + depth i + i ≤ dimension i) :
    Circular ↔ ∀ (B : Polynomial ℕ) (G : ∀ i, MatrixReader i), (∀ i, Reads i (G i) (B.eval i)) →
      ∀ (l : ∀ i, Fin (dimension i)) (d : ℕ), negligible (fun i ↦ ENNReal.ofReal
        (denseChance i (sets i (l i)) (l i) (plan i) (G i) (precision d i))) := by
  rw [circular_iff_hidden_load hl plan sets hj]
  have he (l : ∀ i, Fin (dimension i)) (G : ∀ i, MatrixReader i) :=
    dense_equivalent (fun i ↦ sets i (l i)) l (fun i ↦ hj i (l i))
      (hs.mono fun i hi ↦ hi (l i)) plan G
  exact ⟨fun h B G hg l ↦ (he l G).mp (h B G hg l),
    fun h B G hg l ↦ (he l G).mpr (h B G hg l)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
