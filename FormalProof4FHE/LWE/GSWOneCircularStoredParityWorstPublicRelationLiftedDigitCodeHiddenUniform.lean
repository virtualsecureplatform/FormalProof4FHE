import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenPlant

/-! # Uniform columns give exactly the original planted experiment -/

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

theorem mean_product {X Y' : Type} [Fintype X] [Fintype Y'] [Nonempty X] [Nonempty Y']
    [SampleableType X] [SampleableType Y'] [SampleableType (X × Y')] (F : X × Y' → ℝ) :
    expectation ($ᵗ (X × Y')) F =
      expectation ($ᵗ X) (fun x ↦ expectation ($ᵗ Y') (fun y ↦ F (x,y))) := by
  simp only [SquaredBias.expectation_uniform_eq_sum_div,Fintype.sum_prod_type,
    Fintype.card_prod,Nat.cast_mul,← Finset.sum_div]
  field_simp

variable (T : Finset (Fin (dimension k)))

def swapEntries : Equiv.Perm ((Fin N → R) × (Fin N → R)) :=
  Function.Involutive.toPerm
    (fun x ↦ (disclose k T x.1 x.2,disclose k T x.2 x.1)) (by
      intro x
      apply Prod.ext <;> funext i <;> by_cases h : i ∈ T <;> simp [disclose,h])

theorem split_mean (F : V → ℝ) :
    (expectation blanks fun r ↦ expectation blanks fun b ↦ F (disclose k T r b)) =
      expectation blanks F := by
  have h := mean_perm (swapEntries k T)
    (fun x ↦ F (disclose k T x.1 x.2)) (fun x ↦ F x.1) (fun _ ↦ rfl)
  rw [mean_product,mean_product] at h
  simpa only [expectation_const] using h

theorem withheld_uniform (F : CType → ℝ) :
    (expectation blanks fun r ↦ expectation (LearningWithErrors.uniformDistr smallLWE)
      fun x ↦ F (withheld k T r x)) = expectation matrices F := by
  have he : expectation ($ᵗ (A0 × (Fin N → R))) (fun x ↦ F (assembled k x.1 x.2)) =
      expectation matrices F := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div,
      Fintype.card_congr (joinColumns k)]
    exact congrArg (· / _) (Equiv.sum_comp (joinColumns k) F)
  rw [mean_product] at he
  simp only [LearningWithErrors.uniformDistr,binary,embeddedBatchProblem,Span.bind_E,
    expectation_pure,withheld]
  rw [swap blanks ($ᵗ A0) (fun r A ↦ expectation blanks fun b ↦
    F (assembled k A (disclose k T r b))),← he]
  apply congrArg (expectation _)
  funext A
  exact split_mean k T (fun b ↦ F (assembled k A b))

noncomputable def columnRate (p : Plan k) (j : Fin N) (g : MatrixReader k)
    (P : ProbComp (A0 × (Fin N → R))) :=
  expectation secrets fun t ↦ if t j then expectation blanks fun r ↦
    expectation P fun x ↦ trialValue k p j g (plantRow k j t (withheld k T r x)) t
  else 0

theorem column_uniform (p : Plan k) (j : Fin N) (g : MatrixReader k) :
    columnRate k T p j g (LearningWithErrors.uniformDistr smallLWE) = kernelLoad k p j g := by
  rw [load_planted,columnRate,plantedRate]
  apply congrArg (expectation secrets)
  funext t
  split
  · exact withheld_uniform k T (fun C ↦ trialValue k p j g (plantRow k j t C) t)
  rfl

theorem circular_iff_uniform_column (hl : Hard size) (plan : ∀ i, Plan i)
    (sets : ∀ i, Finset (Fin (dimension i))) :
    Circular ↔ ∀ (P : Polynomial ℕ) (G : ∀ i, MatrixReader i), (∀ i, Reads i (G i) (P.eval i)) →
      ∀ l : ∀ i, Fin (dimension i),
        negligible (fun i ↦ ENNReal.ofReal (columnRate i (sets i) (plan i) (l i) (G i)
          (LearningWithErrors.uniformDistr (binary (size i - 1) (dimension i)
            (RecursiveQuadraticParameters.narrow i))))) := by
  simp_rw [column_uniform]
  exact circular_iff_kernel_load hl plan

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
