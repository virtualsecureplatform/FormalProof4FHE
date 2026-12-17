import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeRank

/-! # Restricting the uniform target game to large binary spans -/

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



noncomputable def richRate (f : Guess k) :=
  average k fun H E e ↦ expectation ($ᵗ Key) fun p ↦
    if rich k f H E e p then score k f H E e p else 0

theorem rich_le (f : Guess k) : richRate k f ≤ assisted k f := by
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  apply Span.mono_E
  intro p
  split
  · exact le_rfl
  unfold score
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ by unfold scoreAt; split <;> norm_num)
    (Nat.cast_nonneg _)

theorem rich_bound (f : Guess k) :
    ∃ g : Answers k, assisted k f ≤ coveredRate k f g + richRate k f := by
  obtain ⟨g,hg⟩ := thin_cover k f
  refine ⟨g,?_⟩
  simp only [assisted,coveredRate,richRate,average,← expectation_add]
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  apply Span.mono_E
  intro p
  by_cases h : rich k f H E e p
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_left (div_nonneg (Finset.sum_nonneg fun _ _ ↦ by
      simp only [creditFor]; split <;> norm_num) (Nat.cast_nonneg _))
  rw [ite_eq_right h,add_zero]
  unfold score conditional
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro s hs
  simp only [creditFor,predict_query,(Finset.mem_filter.mp hs).2]
  unfold scoreAt
  split
  next hv =>
    have ha := hg H E e p h _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hv,s,hs,rfl⟩)
    rw [ite_eq_left (And.intro ha hv)]
  split <;> norm_num

theorem circular_iff_rich (hl : Hard depth) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (richRate j (F j))) := by
  rw [circular_iff_assisted hl]
  constructor
  · intro h B F hf
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (rich_le j _)) (h B F hf)
  intro h B F hf
  choose G hG using fun j ↦ rich_bound j (F j)
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (hG j))
    (negligible_ofReal_add (covered_small hl B F G hf) (h B F hf))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
