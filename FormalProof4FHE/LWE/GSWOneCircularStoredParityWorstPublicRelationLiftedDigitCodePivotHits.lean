import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotBalanced

/-! # Pairwise control of hits at one fixed nonzero target -/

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

noncomputable def hit (v : Y) (t : Secret k) (C : CType) : ℝ :=
  if imageOf k C t = v then 1 else 0

theorem hit_nonneg (v : Y) (t : Secret k) (C : CType) : 0 ≤ hit k v t C := by
  unfold hit
  split <;> norm_num

theorem hit_mean (v : Y) (hv : (0 : Y) ≠ v) (t : Secret k) :
    Q * expectation matrices (hit k v t) ≤ 1 := by
  by_cases h : blank k = t
  · subst t
    unfold hit
    simp [blank_image,hv,expectation_const]
  have he := force_law k v t h (fun _ ↦ 1)
  rw [expectation_const] at he
  exact he.ge

theorem image_adjust (t : Secret k) (i : Fin N) (C : CType) (w : Y) :
    imageOf k (C - adjust k (blank k) i w) t =
      if t i then imageOf k C t + w else imageOf k C t := by
  have h := gap_sub k (blank k) t C (adjust k (blank k) i w)
  rw [gap_adjust,gap,gap,blank_image,blank_image,zero_sub,zero_sub] at h
  apply neg_injective
  rw [h]
  cases t i <;> simp [blank]; abel

theorem hit_cross (v : Y) (hv : (0 : Y) ≠ v) (t u : Secret k) (i : Fin N)
    (ht : t i = true) (hu : u i = false) :
    Q^2 * (expectation matrices fun C ↦ hit k v t C * hit k v u C) ≤ 1 := by
  let F := fun C ↦ hit k v t C * hit k v u C
  have he (C : CType) : ∑ w : Y, F (C - adjust k (blank k) i w) = hit k v u C := by
    simp only [F,hit,image_adjust,ht,hu,ite_true,Bool.false_eq_true,ite_false,
      ← Finset.sum_mul]
    have hx (w : Y) : imageOf k C t + w = v ↔ w = v - imageOf k C t := by rw [add_comm,eq_sub_iff_add_eq]
    simp only [hx,Finset.sum_ite_eq',Finset.mem_univ,ite_true,one_mul]
  have hh : Q * expectation matrices F = expectation matrices (hit k v u) := by
    calc
      _ = ∑ _w : Y, expectation matrices F := by simp
      _ = ∑ w : Y, expectation matrices (fun C ↦ F (C - adjust k (blank k) i w)) :=
        Finset.sum_congr rfl fun w _ ↦ (mean_perm (Equiv.subRight (adjust k (blank k) i w))
          _ F (fun _ ↦ rfl)).symm
      _ = _ := by
        rw [← Span.sum_E matrices (fun w C ↦ F (C - adjust k (blank k) i w))]
        simp_rw [he]
  rw [sq,mul_assoc]
  exact (congrArg (fun x ↦ Q*x) hh).le.trans (hit_mean k v hv u)

theorem hit_pair (v : Y) (hv : (0 : Y) ≠ v) (t u : Secret k) (hne : t ≠ u) :
    Q^2 * (expectation matrices fun C ↦ hit k v t C * hit k v u C) ≤ 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  cases ht : t i <;> cases hu : u i <;> simp [ht,hu] at hi
  · simp_rw [mul_comm (hit k v t _)]
    exact hit_cross k v hv u t i hu ht
  exact hit_cross k v hv t u i ht hu

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
