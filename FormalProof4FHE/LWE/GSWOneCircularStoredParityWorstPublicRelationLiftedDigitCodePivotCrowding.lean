import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotTicket

/-! # Comparison of weighted recovery with unique joint recovery -/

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

noncomputable def weight (f : Guess k) (v : Y) (C : CType) (t : Secret k) :=
  hit k v t C * responseAt k f v C t

noncomputable def loadAt (f : Guess k) (v : Y) (S : Finset (Secret k)) (C : CType) :=
  ∑ t ∈ S, weight k f v C t

noncomputable def isolatedAt (f : Guess k) (v : Y) (S : Finset (Secret k)) (C : CType) :=
  ∑ t ∈ S, weight k f v C t * (expectation matrices fun B ↦ ticket k v S C B t)

theorem weight_nonneg (f : Guess k) (v : Y) (C : CType) (t : Secret k) :
    0 ≤ weight k f v C t :=
  mul_nonneg (hit_nonneg k v t C) (response_range k f v C t).1

theorem ticket_comparison (f : Guess k) (v : Y) (hv : (0 : Y) ≠ v)
    (S : Finset (Secret k)) (C : CType) :
    Q * isolatedAt k f v S C ≤ loadAt k f v S C ∧
    Q * loadAt k f v S C ≤ Q^2 * isolatedAt k f v S C +
      occupancy k v S C * loadAt k f v S C := by
  unfold isolatedAt loadAt
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  constructor
  · apply Finset.sum_le_sum
    intro t _
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (weight_nonneg k f v C t)
      ((mul_le_mul_of_nonneg_left (Span.mono_E matrices fun B ↦ ticket_le k v S C B t)
        (by positivity : 0 ≤ Q)).trans (hit_mean k v hv t))
  apply Finset.sum_le_sum
  intro t _
  by_cases h : blank k = t
  · subst t
    simp [weight,hit,blank_image,hv]
  rw [mul_left_comm (Q^2),mul_comm (occupancy k v S C),← mul_add,
    mul_comm Q (weight k f v C t)]
  exact mul_le_mul_of_nonneg_left (ticket_lower k v hv S C t h) (weight_nonneg k f v C t)

private theorem crowding {q o l : ℝ} (hl : 0 ≤ l) (ho : l ≤ o) :
    o * l ≤ 3/4 * q * l + 2 * (o - q/2)^2 := by
  by_cases h : o ≤ 3/4 * q
  · exact (mul_le_mul_of_nonneg_right h hl).trans
      (le_add_of_nonneg_right (by positivity))
  nlinarith [mul_nonneg (sub_nonneg.mpr ho) (sub_nonneg.mpr (le_of_not_ge h)),
    sq_nonneg (o - 5/8*q),sq_nonneg q]

theorem isolated_point (f : Guess k) (v : Y) (hv : (0 : Y) ≠ v)
    (S : Finset (Secret k)) (hs : (S.card : ℝ) = Q^2 / 2) (C : CType) :
    loadAt k f v S C / Q ≤ 4 * isolatedAt k f v S C +
      (8 / Q^4) * (∑ t ∈ S, centeredHit k v t C)^2 := by
  have hn : 0 ≤ loadAt k f v S C := Finset.sum_nonneg fun t _ ↦ weight_nonneg k f v C t
  have ho : loadAt k f v S C ≤ occupancy k v S C :=
    Finset.sum_le_sum fun t _ ↦ mul_le_of_le_one_right
      (hit_nonneg k v t C) (response_range k f v C t).2
  have he : ∑ t ∈ S, centeredHit k v t C = Q * (occupancy k v S C - Q/2) := by
    simp only [centeredHit,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
      nsmul_eq_mul,hs,occupancy]
    ring
  rw [he,mul_pow]
  have hh := (ticket_comparison k f v hv S C).2
  have hu := crowding (q := Q) hn ho
  have hq : 0 < Q := by positivity
  field_simp
  linarith only [hh,hu]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
