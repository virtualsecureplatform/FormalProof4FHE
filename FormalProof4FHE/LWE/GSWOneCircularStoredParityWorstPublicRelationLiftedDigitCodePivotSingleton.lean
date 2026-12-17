import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotKernelGame

/-! # A lower bound on the probability of a unique binary witness -/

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

noncomputable def singletonMass (v : Y) (S : Finset (Secret k)) (t : Secret k) :=
  expectation matrices fun C ↦ hit k v t C *
    (expectation matrices fun B ↦ ticket k v S C B t)

theorem singleton_lower (v : Y) (hv : (0 : Y) ≠ v) (S : Finset (Secret k))
    (hs : (S.card:ℝ) = Q^2 / 2) (t : Secret k) (ht : blank k ≠ t) :
    1 / (2 * Q^2) ≤ singletonMass k v S t := by
  let G := fun u C ↦ hit k v t C * hit k v u C
  have hc (u : Secret k) : Q^2 * (expectation matrices (G u)) ≤ 1 ∨ u = t := by
    by_cases he : t = u
    · exact Or.inr he.symm
    exact Or.inl (hit_pair k v hv t u he)
  have he (C) : Q * hit k v t C ≤ Q^2 *
      (hit k v t C * (expectation matrices fun B ↦ ticket k v S C B t)) +
        ∑ u ∈ S.erase t, G u C := by
    have h := mul_le_mul_of_nonneg_left (Span.mono_E matrices
      (fun B ↦ ticket_union k v S C B t)) (sq_nonneg Q)
    rw [expectation_add,mul_add,matrix_sum k (S.erase t) (fun u B ↦
      hit k v u C * (hit k v t B * hit k v u B)),Finset.mul_sum] at h
    conv_lhs at h => rw [sq,mul_assoc,hit_exact k v t ht,mul_one]
    rw [mul_comm Q (hit k v t C),mul_left_comm (Q^2)]
    refine (mul_le_mul_of_nonneg_left h (hit_nonneg k v t C)).trans ?_
    rw [mul_add,Finset.mul_sum, mul_left_comm (hit k v t C) (Q^2)]
    apply add_le_add
    · exact le_of_eq (by ring)
    apply Finset.sum_le_sum
    intro u hu
    rw [expectation_const_mul,mul_left_comm (Q^2)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hit_nonneg k v u C)
      ((hc u).resolve_right (Finset.mem_erase.mp hu).1)) (hit_nonneg k v t C)
  have h := Span.mono_E matrices he
  rw [expectation_const_mul,hit_exact k v t ht,expectation_add,expectation_const_mul,
    matrix_sum k (S.erase t) G] at h
  have hb : Q^2 * (∑ u ∈ S.erase t, expectation matrices (G u)) ≤ Q^2 / 2 := by
    rw [Finset.mul_sum,← hs]
    refine (Finset.sum_le_sum (s := S.erase t) (fun u hu ↦
      (hc u).resolve_right (Finset.mem_erase.mp hu).1)).trans ?_
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast Finset.card_le_card (Finset.erase_subset t S)
  have hu : (∑ u ∈ S.erase t, expectation matrices (G u)) ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < Q^2)
    linarith only [hb]
  unfold singletonMass
  rw [div_le_iff₀ (by positivity : 0 < 2 * Q^2)]
  linarith only [hu,h]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
