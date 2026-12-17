import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeOrdinary

/-! # Polynomial lists of offsets chosen before the modular challenge -/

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


theorem fixed_fits (f : Guess k) (H : HType) (E : AType) (e z : Body k)
    (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) :
    fitsInstance k (fun p ↦ query k f H E e p z) ((feedPoly+B).eval k) := by
  intro s
  have he : decodeAt k allCols f id (fun _ ↦ L) (fun _ ↦ z) H E e 0 s =
      fun C ↦ query k f H E e (C,imageOf k C s) z := by
    funext C
    unfold query decodeAt feed fill
    congr 2
    apply Prod.ext
    · ext i j
      simp [Disclosure.Selective.mix,common]
    funext j
    simp [joinBody,common,imageOf,add_assoc]
  rw [← he]
  exact decode_gates k allCols f id (fun _ ↦ L) (fun _ ↦ z) H E e 0 s B hf

abbrev Menu (r : ℕ) := HType → AType → Body k → Fin (r+1) → Body k

variable {r : ℕ}

noncomputable def listRate (f : Guess k) (menu : Menu k r) :=
  average k fun H E e ↦ expectation ($ᵗ Key) fun p ↦
    if ∃ i, scoreAt k f H E e p (menu H E e i) = 1 then (1:ℝ) else 0

theorem list_bound (f : Guess k) (menu : Menu k r)
    (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) :
    listRate k f menu ≤ ((r+1:ℕ):ℝ) *
      ((targetLoss k + targetLoss k) + ((1/2:ℝ)^k + peak k ((feedPoly+B).eval k))) := by
  let b := (targetLoss k + targetLoss k) + ((1/2:ℝ)^k + peak k ((feedPoly+B).eval k))
  have hb : average k (fun _ _ _ ↦ ((r+1:ℕ):ℝ) * b) = ((r+1:ℕ):ℝ) * b := by
    simp only [average,expectation_const]
  refine le_trans ?_ hb.le
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  let J := fun i p ↦ scoreAt k f H E e p (menu H E e i)
  have hn (i p) : 0 ≤ J i p := by unfold J scoreAt; split <;> norm_num
  trans expectation ($ᵗ Key) (fun p ↦ ∑ i, J i p)
  · apply Span.mono_E
    intro p
    split
    next h =>
      obtain ⟨i,hi⟩ := h
      exact (show 1 ≤ J i p from hi.ge).trans
        (Finset.single_le_sum (f := fun t ↦ J t p) (fun t _ ↦ hn t p) (Finset.mem_univ i))
    exact Finset.sum_nonneg fun i _ ↦ hn i p
  rw [Span.sum_E _ J]
  trans ∑ _i : Fin (r+1), b
  · exact Finset.sum_le_sum fun i _ ↦ ordinary_bound k _
      (fixed_fits k f H E e (menu H E e i) B hf)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,le_refl]

theorem list_small (hl : Hard depth) (B P : Polynomial ℕ) (F : ∀ j, Guess j)
    (menu : ∀ j, Menu j (P.eval j)) (hf : ∀ j, Fits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (listRate j (F j) (menu j))) := by
  have hu := Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle.scaled
    (P+1) (negligible_ofReal_add (negligible_ofReal_add target_negligible target_negligible)
      (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
        (peak_small hl (feedPoly+B))))
  refine negligible_of_le ?_ hu
  intro j
  rw [Polynomial.eval_add,Polynomial.eval_one]
  exact ENNReal.ofReal_le_ofReal (list_bound j _ _ B (hf j))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
