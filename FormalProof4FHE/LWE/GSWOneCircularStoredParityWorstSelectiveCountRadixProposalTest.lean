import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixProposals

/-! # An explicit binary LWE test from approximate peer sampling -/

open OracleComp Matrix FormalProof4FHE.LWE
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (RecursiveQuadraticParameters.narrow k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (f : Guess k)

open Correction.Affine.Lossy.Gates
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open GSWMixedStoredView
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
open Correction.Affine.Rigidity.Public (swap)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "secrets" => ($ᵗ Secret k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim

variable (G : Response k)

variable (s : Secret k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active (ones ceiling concentration)
variable (C : Seed k)

open Tangent.Clique (guessAt)
open Interaction (Groups)
variable (Q : Polynomial ℕ)
local notation "factor" => (((Q.eval k : ℕ) : ℝ) + 1)

variable {l : ℕ} (tag : Secret k → Fin l → Bool) (m : ℕ)
variable (A : Table k) (b : Record k → Body k)

open Correction.Affine.Rigidity.Public.Rows (witness index)
open Correction.Affine.Rigidity.Public.Rows.Projection
open TFHE.NoiseBounds
variable (H : Matrix (Fin (size k)) (Fin (count k)) (ZMod (modulus k))) (E : Table k)
local notation "Y₀" => (embedRows k C * H + E)

variable (J : HSeed k) (y : Body k)


variable (W : Columns k)

open IntervalCover.Circuit.Gates.Elimination
open Correction.Affine.Rigidity.Public.Rows (Coords)
open LeftoverHash
variable (T : Columns k → Secret k) (P : Polynomial ℕ)
variable (U : Columns k → Secret k)


variable {I : Type} [Fintype I] (G₀ : I → Columns k → Secret k)


theorem proposal_test [Nonempty I] (hk : 8 * (Approx.threshold k) < modulus k)
    (hf : ∀ i, finderFits k (G₀ i) (P.eval k))
    (p : Columns k → ℝ) (h : ∀ V, dispersed k A V G₀ (p V)) :
    ∃ g : Input depth k → Bool, Builds (inputs depth k) {g} ((dualPoly (twoCost P)).eval k) ∧
      (expectation ($ᵗ Columns k) p)^2 ≤
        2 * Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost depth k g := by
  obtain ⟨⟨i,j⟩,_,hz⟩ := Finset.exists_max_image Finset.univ
    (fun a : I × I ↦ twoRate k A (G₀ a.1) (G₀ a.2)) Finset.univ_nonempty
  have hb : (expectation ($ᵗ Columns k) p)^2 ≤ twoRate k A (G₀ i) (G₀ j) := by
    refine (dispersed_bound k A G₀ p h).trans ?_
    refine Finset.expect_le Finset.univ_nonempty fun a _ ↦ ?_
    exact Finset.expect_le Finset.univ_nonempty fun l _ ↦ hz (a,l) (Finset.mem_univ _)
  let V := fun X ↦ pairVector k (G₀ j X) A (G₀ i X)
  obtain ⟨g,hg,he⟩ := Approx.compiled_test k (twoCost P) V
    (two_gates k A (G₀ i) P (G₀ j) (hf i) (hf j))
  refine ⟨g,hg,?_⟩
  rw [← he]
  unfold twoRate at hb
  simp_rw [nearHit_iff] at hb
  exact hb.trans (Approx.finite k V hk)

/-- Missing sampling step. The algorithm need not identify a group, test membership,
or report the successful indices. Only its distribution on guesses matters. -/
def ProposalSampling : Prop :=
  ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
    ¬negligible (fun j ↦ ENNReal.ofReal (leadingRate j (F j) Q)) →
    ∃ (L : Polynomial ℕ) (X : ∀ j, Table j) (r : ℕ → ℕ)
      (G : ∀ j, Fin (r j + 1) → Columns j → Secret j) (p : ∀ j, Columns j → ℝ),
      (∀ j i, finderFits j (G j i) (L.eval j)) ∧
      (∀ j V, dispersed j (X j) V (G j) (p j V)) ∧
      ¬negligible (fun j ↦ ENNReal.ofReal (expectation ($ᵗ Columns j) (p j)))

theorem circular_of_proposals (hl : Hard depth) (hs : ProposalSampling Q) : Circular := by
  have hd : Hard size := Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Suffix.raise
    depth_size Tangent.Clique.Direct.Reorder.Block.fits hl
  rw [circular_iff_leading Q hd]
  intro B F hf
  by_contra hn
  obtain ⟨L,X,r,G,p,hg,hp,he⟩ := hs B F hf hn
  exact he (dispersed_secure L hl X G hg p hp)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
