import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeProjection

/-! # The unprojected part of the joint success event -/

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

noncomputable def contextMean (J : Context k → ℝ) :=
  average k fun H E e ↦ expectation secrets fun s ↦ J (H,E,e,s)

theorem context_bound (J : Context k → ℝ) (a : ℝ) (h : ∀ u, |J u| ≤ a) :
    |contextMean k J| ≤ a := by
  have ha : contextMean k (fun _ ↦ a) = a := by
    simp only [contextMean,average,expectation_const]
  have hb : contextMean k (fun _ ↦ -a) = -a := by
    simp only [contextMean,average,expectation_const]
  have hm (F G : Context k → ℝ) (ht : ∀ u, F u ≤ G u) :
      contextMean k F ≤ contextMean k G :=
    Span.mono_E _ fun H ↦ Span.mono_E _ fun E ↦ Span.mono_E _ fun e ↦
      Span.mono_E _ fun s ↦ ht (H,E,e,s)
  exact abs_le.mpr ⟨hb.ge.trans (hm _ _ (fun u ↦ (abs_le.mp (h u)).1)),
    (hm _ _ (fun u ↦ (abs_le.mp (h u)).2)).trans ha.le⟩

theorem pair_as_mean (f : Guess k) :
    pairRate k f = contextMean k fun u ↦ plantedMean k u.2.2.2 (checked k f u) := by
  unfold pairRate contextMean
  apply congrArg (average k)
  funext H E e
  apply congrArg (expectation _)
  funext s
  unfold plantedMean
  apply congrArg (expectation _)
  funext t
  by_cases h : s = t
  · subst t
    have hd (C : CType) : checked k f (H,E,e,s) C s = 0 := checked_diag k f (H,E,e,s) C
    simp only [ite_true,hd,expectation_const]
  rw [ite_eq_right h]
  rfl

noncomputable def remainder (U : Directions k) (J : Panel k) : Panel k :=
  fun C t ↦ J C t - projected k U J C t

noncomputable def remainderRate (f : Guess k) (U : Spaces k) :=
  contextMean k fun u ↦
    let J := remainder k (U u) (checked k f u)
    plantedMean k u.2.2.2 J - singleMean k J

theorem rate_identity (f : Guess k) (U : Spaces k) :
    pairRate k f - remainderRate k f U =
      contextMean k (fun u ↦ singleMean k (checked k f u) + part k f U u) := by
  rw [pair_as_mean]
  unfold remainderRate contextMean average
  simp only [← SquaredBias.expectation_sub]
  apply congrArg (expectation _)
  funext H
  apply congrArg (expectation _)
  funext E
  apply congrArg (expectation _)
  funext e
  apply congrArg (expectation _)
  funext s
  unfold part plantedMean singleMean remainder
  simp only [SquaredBias.expectation_sub]
  ring

theorem remainder_bound (f : Guess k) (U : Spaces k) :
    ∃ u, |pairRate k f - remainderRate k f U| ≤
      singleMean k (checked k f u) + |part k f U u| := by
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ
    (fun v ↦ singleMean k (checked k f v) + |part k f U v|) Finset.univ_nonempty
  refine ⟨u,?_⟩
  rw [rate_identity]
  apply context_bound
  intro v
  refine (abs_add_le _ _).trans (le_trans ?_ (hu v (Finset.mem_univ _)))
  have hn : 0 ≤ singleMean k (checked k f v) := by
    conv_lhs => rw [← expectation_const matrices (0:ℝ)]
    apply Span.mono_E
    intro C
    conv_lhs => rw [← expectation_const secrets (0:ℝ)]
    apply Span.mono_E
    intro t
    rcases checked_bit k f v C t with h|h <;> norm_num [h]
  rw [abs_of_nonneg hn]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
