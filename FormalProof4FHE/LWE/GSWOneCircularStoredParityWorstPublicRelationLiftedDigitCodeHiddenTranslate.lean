import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenGame

/-! # Row translations preserve the distribution of the disclosed LWE matrix -/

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

variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k))

noncomputable def hiddenMean (F : CType → ℝ) :=
  expectation blanks fun r ↦ expectation realCol fun x ↦ F (withheld k T r x)

noncomputable def shiftMasks (u : Y) : A0 :=
  Matrix.of fun a i ↦ if i = j then u (columnOrder k (some a)) else 0

noncomputable def shiftHead (u : Y) : V :=
  fun i ↦ if i = j then u (columnOrder k none) else 0

theorem translate_draw (hj : j ∉ T) (u : Y) (r : V) (A : A0) (z : U → R) (e : V) :
    withheld k T (r + shiftHead k j u)
      (A + shiftMasks k j u,z ᵥ* (A + shiftMasks k j u) + e) =
    restoreRow k u j (withheld k T r (A,z ᵥ* A + e)) := by
  ext i l
  obtain ⟨a,rfl⟩ := (columnOrder k).surjective l
  cases a with
  | some a =>
    by_cases hi : i = j <;>
      simp [withheld,assembled_tail,restoreRow,adjust,blank,shiftMasks,hi]
  | none =>
    by_cases hi : i = j
    · simp [withheld,assembled_head,restoreRow,adjust,blank,disclose,hi,hj,shiftHead]
    have he : (z ᵥ* (A + shiftMasks k j u)) i = (z ᵥ* A) i := by
      simp [vecMul,dotProduct,shiftMasks,hi]
    simp [withheld,assembled_head,restoreRow,adjust,disclose,hi,shiftHead,he]

theorem uniform_add {X : Type} [Fintype X] [SampleableType X] [AddCommGroup X]
    (v : X) (F : X → ℝ) :
    (expectation ($ᵗ X) fun x ↦ F (x+v)) = expectation ($ᵗ X) F :=
  mean_perm (Equiv.addRight v) _ F (fun _ ↦ rfl)

theorem hidden_shift (hj : j ∉ T) (u : Y) (F : CType → ℝ) :
    hiddenMean k T (fun C ↦ F (restoreRow k u j C)) = hiddenMean k T F := by
  simp only [hiddenMean,LearningWithErrors.distr,binary,embeddedBatchProblem,
    Span.bind_E,expectation_pure]
  conv_rhs => rw [← uniform_add (shiftHead k j u)]
  apply congrArg (expectation _)
  funext r
  conv_rhs => rw [← uniform_add (shiftMasks k j u)]
  simp_rw [translate_draw k T j hj]

theorem hidden_sum {I : Type} (s : Finset I) (F : I → CType → ℝ) :
    hiddenMean k T (fun C ↦ ∑ i ∈ s, F i C) = ∑ i ∈ s, hiddenMean k T (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hiddenMean,expectation_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← ih]
    simp only [hiddenMean,expectation_add]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
