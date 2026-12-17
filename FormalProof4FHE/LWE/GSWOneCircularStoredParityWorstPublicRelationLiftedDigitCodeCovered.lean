import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeCapacity

/-! # Successful assisted answers outside arbitrary exponential lists -/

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



noncomputable def creditFor (f : Guess k) (g : Answers k) (H : HType) (E : AType)
    (e : Body k) (C : CType) (s : Secret k) : ℝ :=
  let a := predict k f H E e s C
  if listed k g H E e (C,imageOf k C s) a ∧ imageOf k C a = imageOf k C s then 1 else 0

theorem planted_credit (f : Guess k) (g : Answers k) (H : HType) (E : AType)
    (e : Body k) (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) :
    (expectation ($ᵗ CType) fun C ↦ expectation secrets (creditFor k f g H E e C)) ≤
      (1/2:ℝ)^k + peak k ((feedPoly+B).eval k) := by
  let T := predict k f H E e
  have hc := (check_bounds k T (fun s ↦
    decode_gates k allCols f id (fun _ ↦ L) (residual k) H E e 0 s B hf)).2
  apply le_of_add_le_add_right (a := correctRate k T)
  trans (1/2:ℝ)^k + verifyRate k T
  · unfold correctRate verifyRate
    conv_rhs => lhs; rw [← expectation_const ($ᵗ CType) ((1/2:ℝ)^k)]
    rw [← expectation_add,← expectation_add]
    apply Span.mono_E
    intro C
    refine le_trans ?_ (add_le_add (listed_bound k g H E e C) le_rfl)
    rw [← expectation_add,← expectation_add]
    apply Span.mono_E
    intro s
    let hit := fun t ↦ listed k g H E e (C,imageOf k C s) t
    let ok := fun t ↦ imageOf k C t = imageOf k C s
    suffices ∀ t : Secret k, (if hit t ∧ ok t then (1:ℝ) else 0) +
        (if t = s then 1 else 0) ≤ (if hit s then 1 else 0) + (if ok t then 1 else 0) by
      exact this (T s C)
    intro t
    by_cases h : t = s
    · subst t
      simp [show ok s from rfl]
    rw [ite_eq_right h,add_zero]
    by_cases hv : ok t
    · rw [ite_eq_left hv]
      split_ifs <;> norm_num
    simp only [hv,and_false,ite_false,add_zero]
    split <;> norm_num
  linarith

noncomputable def coveredRate (f : Guess k) (g : Answers k) :=
  average k fun H E e ↦ expectation ($ᵗ Key)
    (conditional k (creditFor k f g H E e))

theorem covered_bound (f : Guess k) (g : Answers k)
    (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) :
    coveredRate k f g ≤ (targetLoss k + targetLoss k) +
      ((1/2:ℝ)^k + peak k ((feedPoly+B).eval k)) := by
  let b := (targetLoss k + targetLoss k) + ((1/2:ℝ)^k + peak k ((feedPoly+B).eval k))
  have hb : average k (fun _ _ _ ↦ b) = b := by simp only [average,expectation_const]
  refine le_trans ?_ hb.le
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  have ht := target_bound k (conditional k (creditFor k f g H E e))
    (conditional_range k _ (fun C s ↦ by simp only [creditFor]; split <;> norm_num))
  rw [abs_sub_comm,conditional_law] at ht
  exact (sub_le_iff_le_add.mp ((le_abs_self _).trans ht)).trans
    (add_le_add le_rfl (planted_credit k f g H E e B hf))

theorem covered_small (hl : Hard depth) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (G : ∀ j, Answers j) (hf : ∀ j, Fits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (coveredRate j (F j) (G j))) :=
  negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (covered_bound j _ _ B (hf j)))
    (negligible_ofReal_add (negligible_ofReal_add target_negligible target_negligible)
      (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible (peak_small hl (feedPoly+B))))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
