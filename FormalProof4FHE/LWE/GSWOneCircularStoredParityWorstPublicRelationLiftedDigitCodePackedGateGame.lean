import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePackedGate

/-! # Circular security and the number of correct answers after filtering fresh inputs -/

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

open Correction.Affine.Digits
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Distinct (Seeds)
open Sampler.Gates (Generator)
open Sampler.Counting (refRate)
open Filter
open scoped Topology

theorem gate_iff (hl : Hard size) (P B : Polynomial ℕ) (F : ∀ j, Guess j)
    (I : ∀ j, Positions j) (g : ∀ j, View j → Bool)
    (hf : ∀ j, Fits j (F j) (P.eval j))
    (hg : ∀ j, Builds (Circuit.wires j) {g j} (B.eval j))
    (hs : ∀ᶠ j in atTop, sparseGate j (I j) (F j) (g j)) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) ↔
    negligible (fun j ↦ ENNReal.ofReal (rejectedWins j (F j) (g j))) := by
  constructor
  · exact fun h ↦ negligible_of_le
      (fun j ↦ ENNReal.ofReal_le_ofReal (rejected_le j (g j) F)) h
  intro h
  have ha := fresh_of_few_correct hl (B+P+1) (fun j ↦ gatedGuess j (F j) (g j))
    (fun j ↦ gated_small j _ _ P B (hf j) (hg j)) I
    (hs.mono fun j hj ↦ gate_few j _ _ _ hj)
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (gated_upper j F g))
    (negligible_ofReal_add h ha)

theorem circular_iff_sparse_gate (hl : Hard size) (I : ∀ j, Positions j) :
    Circular ↔ ∀ (P : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (P.eval j)) →
      ∃ (B : Polynomial ℕ) (g : ∀ j, View j → Bool),
        (∀ j, Builds (Circuit.wires j) {g j} (B.eval j)) ∧
        (∀ᶠ j in atTop, sparseGate j (I j) (F j) (g j)) ∧
        negligible (fun j ↦ ENNReal.ofReal (rejectedWins j (F j) (g j))) := by
  rw [StoredParity.Circuit.circular_iff_oneWay
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
      (r := size) Tangent.Clique.Direct.Reorder.Block.fits hl)]
  constructor
  · intro h P F hf
    let g := fun j (_ : View j) ↦ false
    refine ⟨0,g,?_,?_,negligible_of_le
      (fun j ↦ ENNReal.ofReal_le_ofReal (rejected_le j (g j) F)) (h P F hf)⟩
    · intro j
      rw [Polynomial.eval_zero]
      exact .constant _ false
    · filter_upwards with j
      intro x
      simp [keptCorrect,g]
  intro h P F hf
  obtain ⟨B,g,hg,hs,hr⟩ := h P F hf
  exact (gate_iff hl P B F I g hf hg hs).mpr hr

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
