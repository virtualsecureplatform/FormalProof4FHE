import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotCrowding

/-! # Splitting on one bit of the secret -/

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

def side (j : Fin N) (b : Bool) := Finset.univ.filter fun t : Secret k ↦ t j = b

theorem sides_sum (j : Fin N) (F : Secret k → ℝ) :
    (∑ t ∈ side k j true, F t) + (∑ t ∈ side k j false, F t) = ∑ t, F t := by
  simpa only [side,Bool.not_eq_true] using
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Secret k ↦ t j = true) F)

theorem sides_half (j : Fin N) (b : Bool) : ((side k j b).card : ℝ) = Q^2 / 2 := by
  let flip := fun t : Secret k ↦ fun l ↦ if l = j then !(t l) else t l
  have he (t) : flip (flip t) = t := by
    funext l
    by_cases h : l = j <;> simp [flip,h]
  have hc : (side k j true).card = (side k j false).card := by
    apply Finset.card_bij (fun t _ ↦ flip t)
    · intro t ht
      simp [side,flip,(Finset.mem_filter.mp ht).2]
    · intro t _ u _ h
      exact Function.Involutive.injective he h
    intro u hu
    exact ⟨flip u,by simp [side,flip,(Finset.mem_filter.mp hu).2],he u⟩
  have hx := sides_sum k j (fun _ ↦ 1)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,size_identity,hc] at hx
  cases b
  · linarith
  rw [hc]
  linarith

noncomputable def halfRate (f : Guess k) (v : Y) (S : Finset (Secret k)) :=
  expectation matrices fun C ↦ (1/Q) * loadAt k f v S C

noncomputable def isolatedRate (f : Guess k) (v : Y) (S : Finset (Secret k)) :=
  expectation matrices (isolatedAt k f v S)

theorem half_split (f : Guess k) (v : Y) (j : Fin N) :
    halfRate k f v (side k j true) + halfRate k f v (side k j false) =
      naturalRate k f v := by
  rw [halfRate,halfRate,← expectation_add,naturalRate,← expectation_const_mul]
  apply congrArg (expectation matrices)
  funext C
  rw [← mul_add,loadAt,loadAt,sides_sum,SquaredBias.expectation_uniform_eq_sum_div,size_identity]
  have hw (t) : weight k f v C t =
      if imageOf k C t = v then responseAt k f v C t else 0 := by
    unfold weight hit
    split <;> simp
  simp_rw [hw]
  field_simp

theorem half_bounds (f : Guess k) (v : Y) (hv : (0 : Y) ≠ v)
    (S : Finset (Secret k)) (hs : (S.card:ℝ) = Q^2 / 2) :
    isolatedRate k f v S ≤ halfRate k f v S ∧
    halfRate k f v S ≤ 4 * isolatedRate k f v S + 4 / Q := by
  constructor
  · apply Span.mono_E
    intro C
    rw [one_div,le_inv_mul_iff₀ (by positivity : 0 < Q)]
    exact (ticket_comparison k f v hv S C).1
  have hh := Span.mono_E matrices fun C ↦ isolated_point k f v hv S hs C
  simp only [expectation_add,expectation_const_mul] at hh
  unfold halfRate isolatedRate
  simp only [one_div,inv_mul_eq_div]
  refine hh.trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (subset_variance k v hv S) (by positivity : 0 ≤ 8 / Q^4)).trans_eq ?_
  rw [hs]
  field_simp
  ring

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
