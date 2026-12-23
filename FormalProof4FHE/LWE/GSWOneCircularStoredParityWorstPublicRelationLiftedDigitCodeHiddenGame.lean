import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenTrial

/-! # An equivalent planted recovery game with a real binary LWE column -/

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
local notation "S" => batch (modulus k) (size k - 1) N W
local notation "InCol" => (A0 × (Fin N → R))
local notation "realCol" => LearningWithErrors.distr smallLWE
local notation "randCol" => LearningWithErrors.uniformDistr smallLWE

theorem col_average {X Y' : Type} [Fintype X] [Fintype Y'] (P Q' : ProbComp X)
    (μ : ProbComp Y') (F : X → Y' → ℝ) {a : ℝ}
    (h : ∀ y, |(expectation P fun x ↦ F x y) - (expectation Q' fun x ↦ F x y)| ≤ a) :
    |(expectation P fun x ↦ expectation μ (F x)) -
      (expectation Q' fun x ↦ expectation μ (F x))| ≤ a := by
  rw [swap P μ F,swap Q' μ F]
  exact avg_close μ h

theorem column_close (B : Polynomial ℕ) :
    ∃ f : Input shorter k → Bool, Builds (inputs shorter k) {f} ((trialPoly B).eval k) ∧
      ∀ (T : Finset (Fin N)) (p : Plan k) (j : Fin N) (g : MatrixReader k), Reads k g (B.eval k) →
        |columnRate k T p j g realCol - kernelLoad k p j g| ≤
          Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost shorter k f := by
  obtain ⟨f,hf,h⟩ := col_max k ((trialPoly B).eval k)
  refine ⟨f,hf,?_⟩
  intro T p j g hg
  rw [← column_uniform k T p j g]
  apply avg_close
  intro t
  by_cases ht : t j = true
  · simp only [ht,ite_true]
    apply avg_close
    intro r
    unfold trialValue
    apply col_average
    intro H
    apply col_average
    intro E
    apply col_average
    intro e
    have hb := h _ (trial_build k T p j t g r H E e B hg)
    simpa only [colAdv,trialBit,decide_eq_true_eq] using hb
  simp only [ite_eq_right ht,sub_self,abs_zero]
  exact (abs_nonneg _).trans (h _ (trial_build k T p j t g 0 0 0 0 B hg))

theorem circular_iff_lwe_column (hl : Hard shorter) (plan : ∀ i, Plan i)
    (sets : ∀ i, Finset (Fin (dimension i))) :
    Circular ↔ ∀ (P : Polynomial ℕ) (G : ∀ i, MatrixReader i), (∀ i, Reads i (G i) (P.eval i)) →
      ∀ l : ∀ i, Fin (dimension i),
        negligible (fun i ↦ ENNReal.ofReal (columnRate i (sets i) (plan i) (l i) (G i)
          (LearningWithErrors.distr (binary (size i - 1) (dimension i)
            (RecursiveQuadraticParameters.narrow i))))) := by
  have hs : Hard size := Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Suffix.raise
    (fun i ↦ Nat.sub_le _ _) Tangent.Clique.Direct.Reorder.Block.fits hl
  rw [circular_iff_kernel_load hs plan]
  constructor
  · intro h P G hg l
    choose f hf he using fun i ↦ column_close i P
    refine negligible_of_le ?_ (negligible_ofReal_add (hl (trialPoly P) f hf) (h P G hg l))
    intro i
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp
      (abs_le.mp (he i (sets i) (plan i) (l i) (G i) (hg i))).2)
  intro h P G hg l
  choose f hf he using fun i ↦ column_close i P
  refine negligible_of_le ?_ (negligible_ofReal_add (hl (trialPoly P) f hf) (h P G hg l))
  intro i
  have ht := he i (sets i) (plan i) (l i) (G i) (hg i)
  rw [abs_sub_comm] at ht
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (abs_le.mp ht).2)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
