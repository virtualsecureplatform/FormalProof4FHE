import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenQueries

/-! # Uniform kernel experiments and the original dimension assumption -/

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

theorem no_disclosure (F : CType → ℝ) :
    hiddenMean k ∅ F = expectation matrices F := by
  rw [← withheld_uniform k ∅ F]
  have h (r b : V) : disclose k ∅ r b = r := by funext i; simp [disclose]
  simp only [hiddenMean,LearningWithErrors.distr,LearningWithErrors.uniformDistr,
    binary,embeddedBatchProblem,Span.bind_E,expectation_pure,withheld,h,expectation_const]

theorem load_empty (p : Plan k) :
    hiddenLoad k ∅ j p g = kernelLoad k p j g :=
  no_disclosure k _

noncomputable def uniformTree :=
  expectation ($ᵗ HType) fun H ↦ expectation Z fun E ↦ expectation err fun e ↦
    expectation matrices fun C ↦ ((treeAnswers k j g C H E e).card:ℝ)/Q

theorem tree_empty : treeLoad k ∅ j g = uniformTree k j g := by
  unfold treeLoad coreLoad
  simp_rw [no_disclosure]
  rfl

noncomputable def pruningCost := ((halfN+1:ℕ) : ℝ) * tagLoss k

theorem pruning_small : negligible (fun i ↦ ENNReal.ofReal (pruningCost i)) := by
  have h := scaled ((Polynomial.X+1)^5+1) tag_loss_small
  simpa only [pruningCost,scale,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_one] using h

theorem uniform_tree_bounds :
    uniformTree k j g ≤ kernelLoad k ordP j g ∧
      kernelLoad k ordP j g ≤ uniformTree k j g + pruningCost k := by
  rw [← tree_empty,← load_empty]
  have ht : (∅ : Finset (Fin N)).card + depth k ≤ halfN := by
    rw [Finset.card_empty,zero_add]
    exact Nat.pow_le_pow_right (by unfold scale; omega : 0 < scale k) (by decide : 2 ≤ 5)
  exact ⟨core_le k ∅ j _ _ _ _ _,tree_bound k ∅ j (Finset.notMem_empty _) ht g⟩

theorem circular_iff_uniform_tree (hl : Hard size) :
    Circular ↔ ∀ (B : Polynomial ℕ) (G : ∀ i, MatrixReader i), (∀ i, Reads i (G i) (B.eval i)) →
      ∀ l : ∀ i, Fin (dimension i), negligible (fun i ↦ ENNReal.ofReal
        (uniformTree i (l i) (G i))) := by
  rw [circular_iff_kernel_load hl orderedPlan]
  constructor
  · intro h B G hg l
    exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal
      (uniform_tree_bounds i _ _).1) (h B G hg l)
  intro h B G hg l
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal
    (uniform_tree_bounds i _ _).2) (negligible_ofReal_add (h B G hg l) pruning_small)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
