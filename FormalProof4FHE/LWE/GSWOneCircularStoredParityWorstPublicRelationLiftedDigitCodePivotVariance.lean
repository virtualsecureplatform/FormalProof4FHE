import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotHits

/-! # Second moment for a prescribed set of binary openings -/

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

noncomputable def centeredHit (v : Y) (t : Secret k) (C : CType) :=
  Q * hit k v t C - 1

theorem hit_exact (v : Y) (t : Secret k) (h : blank k ≠ t) :
    Q * expectation matrices (hit k v t) = 1 := by
  have he := force_law k v t h (fun _ ↦ 1)
  rw [expectation_const] at he
  exact he.symm

theorem centered_mean (v : Y) (t : Secret k) (h : blank k ≠ t) :
    expectation matrices (centeredHit k v t) = 0 := by
  unfold centeredHit
  rw [SquaredBias.expectation_sub,expectation_const_mul,expectation_const,hit_exact k v t h,sub_self]

theorem centered_cross (v : Y) (hv : (0 : Y) ≠ v) (t u : Secret k) (hne : t ≠ u) :
    (expectation matrices fun C ↦ centeredHit k v t C * centeredHit k v u C) ≤ 0 := by
  have he (C) : centeredHit k v (blank k) C = -1 := by simp [centeredHit,hit,blank_image,hv]
  by_cases ht : blank k = t
  · subst t
    simp_rw [he,expectation_const_mul,centered_mean k v u hne,mul_zero]
    exact le_rfl
  by_cases hu : blank k = u
  · subst u
    simp_rw [he,mul_comm _ (-1:ℝ),expectation_const_mul,centered_mean k v t ht,mul_zero]
    exact le_rfl
  have hx (C) : centeredHit k v t C * centeredHit k v u C =
      Q^2 * (hit k v t C * hit k v u C) - Q * hit k v t C - centeredHit k v u C := by
    unfold centeredHit
    ring
  simp_rw [hx,SquaredBias.expectation_sub,expectation_const_mul,hit_exact k v t ht,
    centered_mean k v u hu,sub_zero]
  exact sub_nonpos.mpr (hit_pair k v hv t u hne)

theorem centered_sq (v : Y) (hv : (0 : Y) ≠ v) (t : Secret k) :
    (expectation matrices fun C ↦ centeredHit k v t C * centeredHit k v t C) ≤ Q := by
  have hq : 1 ≤ Q := by exact_mod_cast Fintype.card_pos
  by_cases ht : blank k = t
  · subst t
    simpa only [centeredHit,hit,blank_image,ite_eq_right hv,mul_zero,zero_sub,neg_mul_neg,
      one_mul,expectation_const] using hq
  have he (C) : centeredHit k v t C * centeredHit k v t C =
      Q * (Q * hit k v t C) - Q * hit k v t C - centeredHit k v t C := by
    unfold centeredHit hit
    split <;> ring
  simp_rw [he,SquaredBias.expectation_sub,expectation_const_mul,hit_exact k v t ht,
    centered_mean k v t ht,sub_zero,mul_one]
  exact sub_le_self _ zero_le_one

theorem subset_variance (v : Y) (hv : (0 : Y) ≠ v) (S : Finset (Secret k)) :
    (expectation matrices fun C ↦ (∑ t ∈ S, centeredHit k v t C)^2) ≤ (S.card:ℝ) * Q := by
  simp only [sq,Finset.sum_mul,Finset.mul_sum]
  rw [SquaredBias.expectation_uniform_eq_sum_div,Finset.sum_comm]
  conv_rhs => rw [← nsmul_eq_mul,← Finset.sum_const]
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro t ht
  rw [Finset.sum_comm,Finset.sum_div]
  trans ∑ u ∈ S, if t = u then Q else 0
  · apply Finset.sum_le_sum
    intro u _
    rw [← SquaredBias.expectation_uniform_eq_sum_div]
    split
    next he => subst u; exact centered_sq k v hv t
    next he => exact centered_cross k v hv u t (Ne.symm he)
  simp [ht]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
