import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePackedGateGame

/-! # Isolating a binary solution with an arbitrary bounded payoff -/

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

abbrev BoundedPanel (j : ℕ) := {J : Panel j // ∀ C t, 0 ≤ J C t ∧ J C t ≤ 1}

noncomputable def panel_weight (f : BoundedPanel k) (v : Y) (C : CType) (t : Secret k) :=
  hit k v t C * f.val C t

noncomputable def panel_loadAt (f : BoundedPanel k) (v : Y) (S : Finset (Secret k)) (C : CType) :=
  ∑ t ∈ S, panel_weight k f v C t

noncomputable def panel_isolatedAt (f : BoundedPanel k) (v : Y) (S : Finset (Secret k)) (C : CType) :=
  ∑ t ∈ S, panel_weight k f v C t * (expectation matrices fun B ↦ ticket k v S C B t)

theorem panel_weight_nonneg (f : BoundedPanel k) (v : Y) (C : CType) (t : Secret k) :
    0 ≤ panel_weight k f v C t :=
  mul_nonneg (hit_nonneg k v t C) (f.property C t).1

theorem panel_ticket_comparison (f : BoundedPanel k) (v : Y) (hv : (0 : Y) ≠ v)
    (S : Finset (Secret k)) (C : CType) :
    Q * panel_isolatedAt k f v S C ≤ panel_loadAt k f v S C ∧
    Q * panel_loadAt k f v S C ≤ Q^2 * panel_isolatedAt k f v S C +
      occupancy k v S C * panel_loadAt k f v S C := by
  unfold panel_isolatedAt panel_loadAt
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  constructor
  · apply Finset.sum_le_sum
    intro t _
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (panel_weight_nonneg k f v C t)
      ((mul_le_mul_of_nonneg_left (Span.mono_E matrices fun B ↦ ticket_le k v S C B t)
        (by positivity : 0 ≤ Q)).trans (hit_mean k v hv t))
  apply Finset.sum_le_sum
  intro t _
  by_cases h : blank k = t
  · subst t
    simp [panel_weight,hit,blank_image,hv]
  rw [mul_left_comm (Q^2),mul_comm (occupancy k v S C),← mul_add,
    mul_comm Q (panel_weight k f v C t)]
  exact mul_le_mul_of_nonneg_left (ticket_lower k v hv S C t h) (panel_weight_nonneg k f v C t)

private theorem panel_crowding {q o l : ℝ} (hl : 0 ≤ l) (ho : l ≤ o) :
    o * l ≤ 3/4 * q * l + 2 * (o - q/2)^2 := by
  by_cases h : o ≤ 3/4 * q
  · exact (mul_le_mul_of_nonneg_right h hl).trans
      (le_add_of_nonneg_right (by positivity))
  nlinarith [mul_nonneg (sub_nonneg.mpr ho) (sub_nonneg.mpr (le_of_not_ge h)),
    sq_nonneg (o - 5/8*q),sq_nonneg q]

theorem panel_isolated_point (f : BoundedPanel k) (v : Y) (hv : (0 : Y) ≠ v)
    (S : Finset (Secret k)) (hs : (S.card : ℝ) = Q^2 / 2) (C : CType) :
    panel_loadAt k f v S C / Q ≤ 4 * panel_isolatedAt k f v S C +
      (8 / Q^4) * (∑ t ∈ S, centeredHit k v t C)^2 := by
  have hn : 0 ≤ panel_loadAt k f v S C := Finset.sum_nonneg fun t _ ↦ panel_weight_nonneg k f v C t
  have ho : panel_loadAt k f v S C ≤ occupancy k v S C :=
    Finset.sum_le_sum fun t _ ↦ mul_le_of_le_one_right
      (hit_nonneg k v t C) (f.property C t).2
  have he : ∑ t ∈ S, centeredHit k v t C = Q * (occupancy k v S C - Q/2) := by
    simp only [centeredHit,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
      nsmul_eq_mul,hs,occupancy]
    ring
  rw [he,mul_pow]
  have hh := (panel_ticket_comparison k f v hv S C).2
  have hu := panel_crowding (q := Q) hn ho
  have hq : 0 < Q := by positivity
  field_simp
  linarith only [hh,hu]
noncomputable def panel_halfRate (f : BoundedPanel k) (v : Y) (S : Finset (Secret k)) :=
  expectation matrices fun C ↦ (1/Q) * panel_loadAt k f v S C

noncomputable def panel_isolatedRate (f : BoundedPanel k) (v : Y) (S : Finset (Secret k)) :=
  expectation matrices (panel_isolatedAt k f v S)

theorem panel_half_bounds (f : BoundedPanel k) (v : Y) (hv : (0 : Y) ≠ v)
    (S : Finset (Secret k)) (hs : (S.card:ℝ) = Q^2 / 2) :
    panel_isolatedRate k f v S ≤ panel_halfRate k f v S ∧
    panel_halfRate k f v S ≤ 4 * panel_isolatedRate k f v S + 4 / Q := by
  constructor
  · apply Span.mono_E
    intro C
    rw [one_div,le_inv_mul_iff₀ (by positivity : 0 < Q)]
    exact (panel_ticket_comparison k f v hv S C).1
  have hh := Span.mono_E matrices fun C ↦ panel_isolated_point k f v hv S hs C
  simp only [expectation_add,expectation_const_mul] at hh
  unfold panel_halfRate panel_isolatedRate
  simp only [one_div,inv_mul_eq_div]
  refine hh.trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (subset_variance k v hv S) (by positivity : 0 ≤ 8 / Q^4)).trans_eq ?_
  rw [hs]
  field_simp
  ring
noncomputable def panel_uniqueTest (f : BoundedPanel k) (v : Y) (S : Finset (Secret k)) (C B : CType) :=
  if h : ∃! t, joint k v S C B t then f.val C (Classical.choose h) else 0

theorem panel_unique_sum (f : BoundedPanel k) (v : Y) (S : Finset (Secret k)) (C B : CType) :
    (∑ t ∈ S, panel_weight k f v C t * ticket k v S C B t) = panel_uniqueTest k f v S C B := by
  have hn (t) (ht : t ∈ S) (hx : panel_weight k f v C t * ticket k v S C B t ≠ 0) :
      joint k v S C B t ∧ alone k v S C B t := by
    by_cases h : alone k v S C B t
    · refine ⟨⟨ht,?_,?_⟩,h⟩
      · by_contra hc
        simp [panel_weight,hit,hc] at hx
      by_contra hb
      simp [ticket,h,hit,hb] at hx
    simp [ticket,h] at hx
  unfold panel_uniqueTest
  split
  next h =>
    let t := Classical.choose h
    have hs : joint k v S C B t ∧ ∀ u, joint k v S C B u → u = t := Classical.choose_spec h
    have ha : alone k v S C B t := fun u hu hc hb ↦ hs.2 u ⟨hu,hc,hb⟩
    rw [Finset.sum_eq_single_of_mem t hs.1.1]
    · simp [panel_weight,ticket,ha,hit,hs.1.2.1,hs.1.2.2,t]
    intro u hu he
    exact by_contra fun hx ↦ he (hs.2 u (hn u hu hx).1)
  next h =>
    apply Finset.sum_eq_zero
    intro t ht
    by_contra hx
    obtain ⟨ha,hb⟩ := hn t ht hx
    exact h ⟨t,ha,fun u hu ↦ hb u hu.1 hu.2.1 hu.2.2⟩

theorem panel_isolated_law (f : BoundedPanel k) (v : Y) (S : Finset (Secret k)) :
    panel_isolatedRate k f v S =
      expectation matrices fun C ↦ expectation matrices fun B ↦ panel_uniqueTest k f v S C B := by
  apply congrArg (expectation matrices)
  funext C
  simp_rw [← panel_unique_sum]
  rw [matrix_sum k S (fun t B ↦ panel_weight k f v C t * ticket k v S C B t)]
  simp only [panel_isolatedAt,expectation_const_mul]


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
