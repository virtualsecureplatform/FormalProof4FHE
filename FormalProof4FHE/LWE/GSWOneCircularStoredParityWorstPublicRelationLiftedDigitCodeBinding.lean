import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeProtocol

/-! # Binding of the two independently computed openings -/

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



noncomputable def wrong (f : Guess k) : Trial k :=
  fun H E e C s ↦ if collide k (fun _ ↦ s) (predict k f H E e s) C then 1 else 0

theorem wrong_uniform (f : Guess k) (H : HType) (E : AType) (e : Body k)
    (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) :
    singleMean k (wrong k f H E e) ≤ peak k ((feedPoly+B).eval k) := by
  rw [singleMean,swap ($ᵗ CType) secrets]
  conv_rhs => rw [← expectation_const secrets (peak k ((feedPoly+B).eval k))]
  apply Span.mono_E
  intro s
  have h := (best_exists k ((feedPoly+B).eval k)).choose_spec.choose_spec.2
    (predict k f H E e s) s (decode_gates k allCols f id (fun _ ↦ L)
      (residual k) H E e 0 s B hf)
  rw [collisionRate,Fintype.expect_eq_sum_div_card,← SquaredBias.expectation_uniform_eq_sum_div] at h
  exact h

theorem swap_plant (J : CType → Secret k → ℝ) :
    (expectation secrets fun s ↦ expectation secrets fun t ↦
      if s = t then 0 else expectation ($ᵗ CType) fun C ↦ J (plant k s t C) t) = firstMean k J := by
  rw [swap secrets secrets]
  unfold firstMean
  apply congrArg (expectation _)
  funext t
  apply congrArg (expectation _)
  funext s
  by_cases h : s = t
  · simp [h]
  rw [ite_eq_right h,ite_eq_right (Ne.symm h),plant_law k s t h (fun C ↦ J C t),
    plant_law k t s (Ne.symm h) (fun C ↦ J C t)]
  simp only [@eq_comm _ (imageOf k _ s)]

noncomputable def eitherWrong (f : Guess k) :=
  average k fun H E e ↦ expectation secrets fun s ↦ expectation secrets fun t ↦
    if s = t then 0 else expectation ($ᵗ CType) fun C ↦
      if wrong k f H E e (plant k s t C) s = 1 ∨ wrong k f H E e (plant k s t C) t = 1
        then (1:ℝ) else 0

theorem wrong_bound (f : Guess k) (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) :
    let p := peak k ((feedPoly+B).eval k)
    let a := (p+p) + (1/2:ℝ)^k
    eitherWrong k f ≤ a + a := by
  intro p a
  have hb : average k (fun _ _ _ ↦ a+a) = a+a := by simp only [average,expectation_const]
  refine le_trans ?_ hb.le
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  let J := wrong k f H E e
  have hj (C s) : J C s = 0 ∨ J C s = 1 := by unfold J wrong; split <;> simp
  have h := wrong_uniform k f H E e B hf
  have hu : firstMean k J ≤ a := (first_upper k J hj).trans
    (add_le_add (add_le_add h h) le_rfl)
  refine le_trans ?_ (add_le_add hu hu)
  conv_rhs => rhs; rw [← swap_plant]
  simp only [firstMean,← expectation_add]
  apply Span.mono_E
  intro s
  apply Span.mono_E
  intro t
  by_cases he : s = t
  · simp [he]
  rw [ite_eq_right he,ite_eq_right he,ite_eq_right he,← expectation_add]
  apply Span.mono_E
  intro C
  change (if J (plant k s t C) s = 1 ∨ J (plant k s t C) t = 1 then (1:ℝ) else 0) ≤ _
  rcases hj (plant k s t C) s with h|h <;>
    rcases hj (plant k s t C) t with g|g <;> norm_num [h,g]

theorem wrong_small (hl : Hard depth) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (eitherWrong j (F j))) := by
  have h := peak_small hl (feedPoly+B)
  have hu := negligible_ofReal_add (negligible_ofReal_add h h) DiscreteGaussianTail.half_pow_negligible
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (wrong_bound j _ B (hf j)))
    (negligible_ofReal_add hu hu)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
