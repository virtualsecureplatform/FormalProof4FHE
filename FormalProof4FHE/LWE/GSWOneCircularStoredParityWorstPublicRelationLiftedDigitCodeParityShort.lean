import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeParityAlignment
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVoteWord
import FormalProof4FHE.LWE.GSWOneCircularWalsh

/-! # Fresh circular security and parity on a block of modulus bit length -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
open GSWSelfKey Prediction BoundedMoment GSWSampling Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Parity (walsh bitSign flipBy)
open Fragile (agreesSign vote_wrong)

variable {n : ℕ}

open IntervalCover.Circuit.Gates.Validation (vote_size vote_bound votePoly)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Disclosure.Selective.Counts
open FormalProof4FHE.BlockBinary
open Filter
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "Mat" => Matrix (Fin (scale k)) (Fin N) R
local notation "U" => Secret k
local notation "draw" => ($ᵗ Mat)

open Disclosure.Selective
open Triangle.FreeMask.Extract (size)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Digits.Feedback (Plan)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
local notation "CType" => Matrix (Fin N) (Fin (size k)) R
local notation "Q" => (Fintype.card (Fin (size k) → R) : ℝ)
local notation "HType" => Matrix (Fin (size k)) (Fin (count k)) R
local notation "AType" => Matrix (Fin N) (Fin (count k)) R
local notation "Z" => matrixErrorSampler N (count k) (RecursiveQuadraticParameters.narrow k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)

variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k))

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (square_mean)
local notation "secrets" => ($ᵗ Secret k)
local notation "matrices" => ($ᵗ CType)
local notation "V" => Fin N → R
local notation "A0" => Matrix (Fin (size k - 1)) (Fin N) R
local notation "smallLWE" => binary (size k - 1) N (RecursiveQuadraticParameters.narrow k)
local notation "blanks" => ($ᵗ (Fin N → R))
local notation "signals" => batch (modulus k) (size k - 1) N W
local notation "InCol" => (A0 × (Fin N → R))
local notation "realCol" => LearningWithErrors.distr smallLWE
local notation "randCol" => LearningWithErrors.uniformDistr smallLWE
local notation "costL" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost shorter k

def layout (A : Finset (Fin N)) :=
  j ∉ T ∧ (Tᶜ).card = depth k ∧ A ⊆ T ∧ A.card = scale k ^ 5

theorem layout_exists : ∃ T A, layout k T j A := by
  have hn : N = 2 * scale k ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  have hd : depth k ≤ scale k ^ 5 :=
    Nat.pow_le_pow_right (by unfold scale; omega : 0 < scale k) (by decide : 2 ≤ 5)
  have hp : 1 ≤ depth k := Nat.one_le_pow _ _ (by unfold scale; omega)
  have hr : N - depth k ≤ ((Finset.univ : Finset (Fin N)).erase j).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨T,hT,ht⟩ := Finset.exists_subset_card_eq hr
  obtain ⟨A,hA,ha⟩ := Finset.exists_subset_card_eq
    (show scale k^5 ≤ T.card by omega)
  refine ⟨T,A,fun h ↦ Finset.notMem_erase _ _ (hT h),?_,hA,ha⟩
  rw [Finset.card_compl,Fintype.card_fin]
  omega

theorem layout_admissible (A : Finset (Fin N)) (h : layout k T j A) :
    admissible k T j (readOnly k A) := by
  obtain ⟨_,hc,hs,ha⟩ := h
  apply half_admissible k T j A ha
  rw [Finset.card_sdiff_of_subset hs]
  rw [Finset.card_compl,Fintype.card_fin] at hc
  have hn : N = 2 * scale k ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  have hu : T.card ≤ N := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have he := Finset.card_le_card hs
  omega

theorem circular_iff_short_parity (hl : Hard shorter) (plan : ∀ i, Plan i) :
    Circular ↔ ∀ (B : Polynomial ℕ) (G : ∀ i, MatrixReader i),
      (∀ i, Reads i (G i) (B.eval i)) → ∀ l : ∀ i, Fin (dimension i),
      ∃ (T A : ∀ i, Finset (Fin (dimension i))) (P : Polynomial ℕ)
        (u : ∀ i, Replacement i (↥(A i) → Bool)),
        (∀ i, layout i (T i) (l i) (A i)) ∧
        negligible (fun i ↦ ENNReal.ofReal (lowAlignment i (T i) (l i) (readOnly i (A i))
          (plan i) (G i) (u i) (P.eval i))) := by
  have hs : Hard size := Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Suffix.raise
    (fun i ↦ Nat.sub_le _ _) Tangent.Clique.Direct.Reorder.Block.fits hl
  rw [circular_iff_kernel_load hs plan]
  constructor
  · intro h B G hg l
    choose T A ht using fun i ↦ layout_exists i (l i)
    refine ⟨T,A,1,fun _ _ _ _ _ _ _ ↦ false,ht,?_⟩
    exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal
      (alignment_sandwich i _ _ _ _ _ _ _).1) (h B G hg l)
  intro h B G hg l
  obtain ⟨T,A,P,u,ht,hn⟩ := h B G hg l
  have hu := alignment_secure hl B T l (fun i ↦ readOnly i (A i)) (fun i ↦ (ht i).1)
    (fun i ↦ layout_admissible i _ _ _ (ht i)) plan G hg u
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal
    (alignment_sandwich i (T i) (l i) _ _ _ _ _).2) (negligible_ofReal_add hn (scaled P hu))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
