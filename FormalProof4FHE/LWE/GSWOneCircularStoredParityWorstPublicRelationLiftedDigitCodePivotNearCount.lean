import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotNear

/-! # Many alternative body shifts rarely recover even part of the witness -/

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

open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public.Rows (Coords)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
local notation "TSet" => Finset (Fin N)
local notation "Depth" => Fin (depth k)

variable (T : Finset (Fin (dimension k))) (ht : T.card + depth k ≤ size k)

noncomputable def nearCopies (f : Guess k) (v : Y) (j : Fin N) (H : HType)
    (E : AType) (e : Body k) (C : CType) (t : Secret k) :=
  (Finset.univ.filter (fun u ↦ agreesOff k T (answerAt k f v j H E e (sig u) C) t)).card

noncomputable def nearAverage (f : Guess k) (v : Y) (j : Fin N) : KernelTrial k :=
  fun H E e C B ↦ expectation secrets fun u ↦
    nearScore k T j C B (answerAt k f v j H E e (sig u) C)

theorem near_count (f : Guess k) (v : Y) (j : Fin N) (H : HType) (E : AType) (e : Body k)
    (C B : CType) (hc : ¬ ambiguous k T C) (h : ∃! t, jointKernel k j C B t) :
    nearAverage k T f v j H E e C B =
      (nearCopies k T f v j H E e C (Classical.choose h) : ℝ) / Q^2 := by
  have he (u : Secret k) : ¬ ambiguous k T C ∧ nearHit k T j C B u ↔
      agreesOff k T u (Classical.choose h) := by
    constructor
    · rintro ⟨_,t,ht,ha⟩
      rw [← (Classical.choose_spec h).2 t ht]
      exact ha
    exact fun ha ↦ ⟨hc,_,(Classical.choose_spec h).1,ha⟩
  unfold nearAverage
  rw [SquaredBias.expectation_uniform_eq_sum_div,size_identity]
  congr 1
  trans ∑ u, if agreesOff k T (answerAt k f v j H E e (sig u) C) (Classical.choose h)
    then (1:ℝ) else 0
  · apply Finset.sum_congr rfl
    intro u _
    exact if_congr (he _) rfl rfl
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem near_average_bound (f : Guess k) (v : Y) (j : Fin N) (P : Polynomial ℕ)
    (hf : Fits k f (P.eval k)) :
    Q * jointMean k (nearAverage k T f v j) ≤ partialPeak k T j ((feedPoly+P).eval k) := by
  have hh (H E e) : Q * (expectation matrices fun C ↦ expectation matrices fun B ↦
      nearAverage k T f v j H E e C B) ≤ partialPeak k T j ((feedPoly+P).eval k) := by
    unfold nearAverage
    simp_rw [swap matrices secrets]
    rw [← expectation_const_mul]
    conv_rhs => rw [← expectation_const secrets (partialPeak k T j ((feedPoly+P).eval k))]
    exact Span.mono_E _ fun u ↦ near_rate k T j _ _
      (answer_gates k f v j H E e (sig u) P hf)
  have he := Span.mono_E ($ᵗ HType) fun H ↦ Span.mono_E Z fun E ↦ Span.mono_E err
    fun e ↦ hh H E e
  simp only [expectation_const_mul,expectation_const] at he
  exact he

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
