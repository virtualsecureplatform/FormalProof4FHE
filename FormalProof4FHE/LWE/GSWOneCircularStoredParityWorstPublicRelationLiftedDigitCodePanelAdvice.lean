import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePanelBareGame

/-! # A conditional list bound even with the first matrix fully revealed -/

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

theorem capacity_ratio : (capacity k : ℝ) / Q ≤ (1/2:ℝ)^k := by
  have h := capacity_bound k
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at h
  have he : (2:ℝ)^N = Q^2 := by
    simpa only [Secret,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
      Nat.cast_pow,Nat.cast_ofNat] using size_identity k
  rw [he] at h
  exact le_trans (le_of_eq (by field_simp)) h

theorem second_list (j : Fin N) (C : CType) (S : Finset (Secret k)) :
    (expectation matrices fun B ↦
      if h : ∃! t, jointKernel k j C B t then
        if Classical.choose h ∈ S then (1:ℝ) else 0
      else 0) ≤ (S.card : ℝ) / Q := by
  let J := fun t B ↦ if t j = true then hit k 0 t B else 0
  have hn (t B) : 0 ≤ J t B := by
    unfold J
    split
    · exact hit_nonneg _ _ _ _
    exact le_rfl
  have hh (t) : expectation matrices (J t) ≤ 1/Q := by
    by_cases ht : t j = true
    · have he : blank k ≠ t := fun h ↦ by simp [← h,blank] at ht
      simp only [J,ht,ite_true]
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact (hit_exact k 0 _ he).le
    have he : J t = fun _ ↦ 0 := by funext B; simp [J,ht]
    rw [he,expectation_const]
    positivity
  calc
    _ ≤ expectation matrices (fun B ↦ ∑ t ∈ S, J t B) := by
      apply Span.mono_E
      intro B
      split
      next h =>
        split
        next hs =>
          have ht : jointKernel k j C B (Classical.choose h) := (Classical.choose_spec h).1
          refine le_trans ?_ (Finset.single_le_sum (f := fun t ↦ J t B) (fun t _ ↦ hn t B) hs)
          simp [J,ht.1,hit,ht.2.2]
        exact Finset.sum_nonneg fun t _ ↦ hn t B
      exact Finset.sum_nonneg fun t _ ↦ hn t B
    _ ≤ ∑ _t ∈ S, 1/Q := by
      rw [matrix_sum k S J]
      exact Finset.sum_le_sum fun t _ ↦ hh t
    _ = _ := by simp [div_eq_mul_inv]

theorem second_advice (j : Fin N) (C : CType) (decode : Label → Secret k)
    (label : CType → Secret k → Label) :
    (expectation matrices fun B ↦
      if h : ∃! t, jointKernel k j C B t then
        let t := Classical.choose h
        if decode (label B t) = t then (1:ℝ) else 0
      else 0) ≤ (1/2:ℝ)^k := by
  let S := Finset.univ.image decode
  refine le_trans ?_ ((second_list k j C S).trans
    ((div_le_div_of_nonneg_right ?_ (by positivity)).trans (capacity_ratio k)))
  · apply Span.mono_E
    intro B
    split
    next h =>
      dsimp only
      split
      next he =>
        rw [ite_eq_left (show Classical.choose h ∈ S from
          Finset.mem_image.mpr ⟨_,Finset.mem_univ _,he⟩)]
      split <;> norm_num
    exact le_rfl
  exact_mod_cast (show S.card ≤ capacity k from Finset.card_image_le.trans
    (by rw [Finset.card_univ,Fintype.card_fin]))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
