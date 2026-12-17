import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenBlind

/-! # A finite reduction for partial answers on an LWE column -/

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
variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k)) (r : Fin (dimension k) → ZMod (modulus k)) (f : Finder k)

noncomputable def partialLaw : ℝ :=
  expectation (LearningWithErrors.distr smallLWE) fun x ↦
    if completable k T j (withheld k T r x) (f (withheld k T r x)) then 1 else 0

noncomputable def gapTest (x : A0 × (Fin N → R)) : ProbComp Bool :=
  pure (checkGap k T j r f x)

theorem real_check (hj : j ∉ T) :
    partialLaw k T j r f ≤
      Pr[= true | LearningWithErrors.realExperiment smallLWE (gapTest k T j r f)].toReal := by
  rw [LearningWithErrors.realExperiment,PartialSearch.event,partialLaw]
  simp only [LearningWithErrors.distr,binary,embeddedBatchProblem,Span.bind_E,expectation_pure]
  apply Span.mono_E
  intro A
  apply Span.mono_E
  intro s
  apply support_mono
  intro e he
  simp only [gapTest,probOutput_pure]
  split
  next h =>
    obtain ⟨t,ht,hi,ha⟩ := h
    have hy := (ha j hj).trans ht
    have hb := short_gap k T A r (binaryEmbed s) e (fun i ↦ narrow_support_bound k _
      (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he i)) _ t ha hi
    have hc : checkGap k T j r f (A,binaryEmbed s ᵥ* A + e) = true :=
      decide_eq_true ⟨hy,hb⟩
    simp [hc]
  exact ENNReal.toReal_nonneg

theorem random_check (hj : j ∉ T) :
    Pr[= true | LearningWithErrors.randomExperiment smallLWE (gapTest k T j r f)].toReal ≤
      windowCost k := by
  simp only [LearningWithErrors.randomExperiment,LearningWithErrors.uniformDistr,binary,
    embeddedBatchProblem,bind_assoc,pure_bind]
  rw [PartialSearch.event,← expectation_const ($ᵗ A0) (windowCost k)]
  apply Span.mono_E
  intro A
  rw [PartialSearch.event]
  refine le_trans ?_ (blind_check k T j r f hj A)
  apply Span.mono_E
  intro b
  cases h : checkGap k T j r f (A,b) <;> simp [gapTest,probOutput_pure,h]

theorem partial_finite (hj : j ∉ T) :
    partialLaw k T j r f ≤ LearningWithErrors.realAdvantage smallLWE (gapTest k T j r f) +
      windowCost k := by
  rw [advantage_eq_boolDistAdvantage,ProbComp.boolDistAdvantage]
  refine (real_check k T j r f hj).trans ?_
  exact sub_le_iff_le_add.mp ((sub_le_sub_left (random_check k T j r f hj) _).trans
    (le_abs_self _))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
