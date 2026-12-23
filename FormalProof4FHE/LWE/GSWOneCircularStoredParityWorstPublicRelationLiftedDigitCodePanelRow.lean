import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePanelIsolation

/-! # A random row translation removes the prescribed target -/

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




theorem restore_add (j : Fin N) (u v : Y) (C : CType) :
    restoreRow k u j (restoreRow k v j C) = restoreRow k (u+v) j C := by
  ext a b
  by_cases ha : a = j <;> simp [restoreRow,adjust,ha,blank]; abel

noncomputable def rowPanel (j : Fin N) (J : BoundedPanel k) : BoundedPanel k :=
  ⟨fun C t ↦ expectation targets fun u ↦ J.val (restoreRow k u j C) t,by
    intro C t
    constructor
    · conv_lhs => rw [← expectation_const targets (0:ℝ)]
      exact Span.mono_E targets fun u ↦ (J.property _ _).1
    conv_rhs => rw [← expectation_const targets (1:ℝ)]
    exact Span.mono_E targets fun u ↦ (J.property _ _).2⟩

theorem row_invariant (j : Fin N) (J : BoundedPanel k) (C : CType) (v : Y) (t : Secret k) :
    (rowPanel k j J).val (restoreRow k v j C) t = (rowPanel k j J).val C t := by
  exact mean_perm (Equiv.addRight v)
    (fun u ↦ J.val (restoreRow k u j (restoreRow k v j C)) t)
    (fun u ↦ J.val (restoreRow k u j C) t) fun u ↦ by rw [restore_add]; rfl

theorem row_mean (j : Fin N) (J : BoundedPanel k) (t : Secret k) (ht : t j = true) (v : Y) :
    Q * (expectation matrices fun C ↦ panel_weight k (rowPanel k j J) v C t) =
      expectation matrices (fun C ↦ J.val C t) := by
  let F := fun C ↦ panel_weight k (rowPanel k j J) v C t
  have h (C : CType) : ∑ u : Y, F (restoreRow k u j C) = (rowPanel k j J).val C t := by
    have he (u : Y) : imageOf k C t + u = v ↔ u = v - imageOf k C t := by
      rw [add_comm,eq_sub_iff_add_eq]
    simp only [F,panel_weight,row_invariant]
    simp only [hit,restoreRow,image_adjust,ht,ite_true,he,
      ← Finset.sum_mul,Finset.sum_ite_eq',Finset.mem_univ,one_mul]
  calc
    _ = ∑ _u : Y, expectation matrices F := by simp [F]
    _ = ∑ u : Y, expectation matrices (fun C ↦ F (restoreRow k u j C)) :=
      Finset.sum_congr rfl fun u _ ↦ (mean_perm (Equiv.subRight (adjust k (blank k) j u))
        _ F (fun _ ↦ rfl)).symm
    _ = expectation matrices (fun C ↦ (rowPanel k j J).val C t) := by
      rw [← Span.sum_E matrices (fun u C ↦ F (restoreRow k u j C))]
      simp_rw [h]
    _ = _ := by
      change (expectation matrices fun C ↦ expectation targets fun u ↦ J.val (restoreRow k u j C) t) = _
      rw [swap matrices targets]
      conv_rhs => rw [← expectation_const targets (expectation matrices fun C ↦ J.val C t)]
      apply congrArg (expectation targets)
      funext u
      exact mean_perm (Equiv.subRight (adjust k (blank k) j u)) _ _ fun C ↦ rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
