import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackCappedBound
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePackedGame

/-! # Mask translations and samplers on compressed inputs -/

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

theorem base_mono {J K : Secret k → View k → ℝ} (h : ∀ s v, J s v ≤ K s v) :
    baseMean k J ≤ baseMean k K := by
  unfold baseMean
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro C
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  apply Span.mono_E
  intro s
  exact h s _

theorem base_constant (a : ℝ) : baseMean k (fun _ _ ↦ a) = a := by
  simp only [baseMean,expectation_const]

theorem base_times (a : ℝ) (J : Secret k → View k → ℝ) :
    baseMean k (fun s v ↦ a * J s v) = a * baseMean k J := by
  simp only [baseMean,expectation_const_mul]

def maskResponse (p : Plan k) (f : Guess k) : Response k :=
  fun s v ↦ Feedback.step k p f v s

theorem mask_linear (p : Plan k) (F : ∀ j, Guess j) :
    linearRate k (maskResponse k p (F k)) = wins k (F k) := by
  rw [Feedback.fixed k p F]
  simp only [source,Pair.instanceDraw,Span.bind_E,expectation_pure,linearRate]
  rw [swap secrets]
  rfl

theorem mask_transfer (hl : Hard size) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (plan : ∀ j, Plan j) (hf : ∀ j, Fits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal
      |wins j (F j) - packedRate j (maskResponse j (plan j) (F j))|) := by
  simp_rw [fun j ↦ (mask_linear j (plan j) F).symm]
  apply linear_transfer hl (queryPoly B)
  intro j s i
  rw [query_eval]
  have h := (Correction.translate (native j) (publicSamples j) (show modulus j = 2^width j by
    unfold modulus; rfl) (fun x ↦ F j x i) (hf j i)
    (Feedback.delta j (plan j) s,0)).budget (Nat.le_succ _)
  simp only [Prod.add_def,add_zero] at h
  exact h

variable (p : Plan k) (f : Guess k) (r : Generator k)

noncomputable def capMean (c : Secret k → View k → ℝ) :=
  baseMean k fun s v ↦ Sampler.Capped.mass (Feedback.step k p f v) (r v) (c s v)

noncomputable def probeMean {m : ℕ} (a : Seeds N m) (i : Fin m) :=
  baseMean k fun _ v ↦ Sampler.score (Feedback.step k p f v) (r v) a i

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
