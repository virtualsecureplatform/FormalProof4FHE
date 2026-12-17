import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotVariance

/-! # Isolation by a second independent matrix -/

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

noncomputable def occupancy (v : Y) (S : Finset (Secret k)) (C : CType) :=
  ∑ u ∈ S, hit k v u C

def alone (v : Y) (S : Finset (Secret k)) (C B : CType) (t : Secret k) :=
  ∀ u ∈ S, imageOf k C u = v → imageOf k B u = v → u = t

noncomputable def ticket (v : Y) (S : Finset (Secret k)) (C B : CType) (t : Secret k) :=
  if alone k v S C B t then hit k v t B else 0

theorem ticket_le (v : Y) (S : Finset (Secret k)) (C B : CType) (t : Secret k) :
    ticket k v S C B t ≤ hit k v t B := by
  unfold ticket
  split
  · exact le_rfl
  exact hit_nonneg k v t B

theorem ticket_union (v : Y) (S : Finset (Secret k)) (C B : CType) (t : Secret k) :
    hit k v t B ≤ ticket k v S C B t +
      ∑ u ∈ S.erase t, hit k v u C * (hit k v t B * hit k v u B) := by
  have hn (u) : 0 ≤ hit k v u C * (hit k v t B * hit k v u B) :=
    mul_nonneg (hit_nonneg k v u C) (mul_nonneg (hit_nonneg k v t B) (hit_nonneg k v u B))
  unfold ticket
  split
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun u _ ↦ hn u)
  next h =>
    unfold alone at h
    push Not at h
    obtain ⟨u,hu,hc,hb,he⟩ := h
    rw [zero_add]
    refine le_trans ?_ (Finset.single_le_sum (f := fun u ↦
      hit k v u C * (hit k v t B * hit k v u B)) (fun u _ ↦ hn u)
      (Finset.mem_erase.mpr ⟨he,hu⟩))
    simp [hit,hc,hb]

theorem matrix_sum (S : Finset (Secret k)) (F : Secret k → CType → ℝ) :
    (expectation matrices fun B ↦ ∑ u ∈ S, F u B) =
      ∑ u ∈ S, expectation matrices (F u) := by
  simp only [SquaredBias.expectation_uniform_eq_sum_div]
  rw [Finset.sum_comm,Finset.sum_div]

theorem ticket_lower (v : Y) (hv : (0 : Y) ≠ v) (S : Finset (Secret k)) (C : CType)
    (t : Secret k) (ht : blank k ≠ t) :
    Q ≤ Q^2 * (expectation matrices fun B ↦ ticket k v S C B t) + occupancy k v S C := by
  have h := mul_le_mul_of_nonneg_left (Span.mono_E matrices
    (fun B ↦ ticket_union k v S C B t)) (sq_nonneg Q)
  rw [expectation_add,mul_add,matrix_sum k (S.erase t) (fun u B ↦
    hit k v u C * (hit k v t B * hit k v u B)),Finset.mul_sum] at h
  conv_lhs at h => rw [sq,mul_assoc,hit_exact k v t ht,mul_one]
  refine h.trans (add_le_add le_rfl ?_)
  unfold occupancy
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset t S)
    (fun u _ _ ↦ hit_nonneg k v u C))
  apply Finset.sum_le_sum
  intro u hu
  rw [expectation_const_mul,mul_left_comm]
  exact mul_le_of_le_one_right (hit_nonneg k v u C)
    (hit_pair k v hv t u (Finset.mem_erase.mp hu).1.symm)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
