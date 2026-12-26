import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenCollision

/-! # Exact covariances for anchored binary kernel vectors -/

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

open Correction.Affine.Rigidity.Public.Rows.Projection
open LatticeCrypto TFHE.NoiseBounds
local notation "V" => Fin N → R
local notation "U" => Fin (size k - 1)
local notation "A0" => Matrix U (Fin N) R
local notation "Challenge" => A0 × (Fin N → R)
local notation "chi" => RecursiveQuadraticParameters.narrow k
local notation "smallErr" => ProbComp.sampleIID N chi
local notation "smallLWE" => binary (size k - 1) N chi
local notation "blanks" => ($ᵗ (Fin N → R))

local notation "Rtail" => (U → R)
local notation "Qt" => (Fintype.card Rtail : ℝ)
variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k))

theorem hidden_sub (F G : CType → ℝ) :
    hiddenMean k T (fun C ↦ F C - G C) = hiddenMean k T F - hiddenMean k T G := by
  simp only [hiddenMean,SquaredBias.expectation_sub]

theorem anchored_exact (hj : j ∉ T) (t : Secret k) (ht : t j = true) :
    Q * hiddenMean k T (hit k 0 t) = 1 := by
  have h := hidden_plant_mean k T j hj t ht (fun _ ↦ 1)
  rw [hidden_const] at h
  exact h.symm

theorem anchored_pair (hj : j ∉ T) (t u : Secret k) (ht : t j = true) (hu : u j = true) :
    Q * hiddenMean k T (fun C ↦ hit k 0 t C * hit k 0 u C) =
      hiddenMean k T (coincides k t u) := by
  have he (C : CType) : hit k 0 u (plantRow k j t C) = coincides k t u C := by
    simp only [hit,plantRow,restoreRow,image_adjust,hu,ite_true,← sub_eq_add_neg,
      sub_eq_zero,coincides,eq_comm (a := imageOf k C t)]
  have h := hidden_plant_mean k T j hj t ht (hit k 0 u)
  simp_rw [he] at h
  rw [h]
  refine congrArg (fun x : ℝ ↦ Q * x) ?_
  apply congrArg (hiddenMean k T)
  funext C
  by_cases ha : imageOf k C t = 0 <;> simp [hit,ha]

theorem hidden_covariance (hj : j ∉ T) (t u : Secret k) (ht : t j = true) (hu : u j = true) :
    hiddenMean k T (fun C ↦ centeredHit k 0 t C * centeredHit k 0 u C) =
      Q * hiddenMean k T (coincides k t u) - 1 := by
  have he (C : CType) : centeredHit k 0 t C * centeredHit k 0 u C =
      Q * (Q * (hit k 0 t C * hit k 0 u C)) - Q * hit k 0 t C - (Q * hit k 0 u C - 1) := by
    unfold centeredHit
    ring
  simp_rw [he,hidden_sub,hidden_factor,hidden_const,anchored_exact k T j hj t ht,
    anchored_exact k T j hj u hu,anchored_pair k T j hj t u ht hu,sub_self,sub_zero]

theorem hidden_cov_le (hj : j ∉ T) (t u : Secret k) (ht : t j = true) (hu : u j = true) :
    hiddenMean k T (fun C ↦ centeredHit k 0 t C * centeredHit k 0 u C) ≤
      (if t = u then Q else 0) + (if agreesOff k T t u then (modulus k : ℝ) else 0) := by
  rw [hidden_covariance k T j hj t u ht hu]
  by_cases he : t = u
  · subst u
    have hc : coincides k t t = fun _ ↦ (1:ℝ) := by funext C; simp [coincides]
    rw [hc,hidden_const,mul_one,ite_eq_left rfl]
    split <;> linarith [Nat.cast_nonneg (α := ℝ) (modulus k)]
  rw [ite_eq_right he,zero_add]
  split
  · exact (sub_le_self _ zero_le_one).trans (disclosed_collision k T t u he)
  next h => rw [outside_collision k T t u h,sub_self]

theorem agreements_card (t : Secret k) (S : Finset (Secret k)) :
    (S.filter (agreesOff k T t)).card ≤ 2^T.card := by
  have h : (S.filter (agreesOff k T t)).card ≤ Fintype.card (↥T → Bool) := by
    rw [← Finset.card_univ]
    apply Finset.card_le_card_of_injOn (readOnly k T) (fun _ _ ↦ Finset.mem_univ _)
    intro u hu v hv he
    funext i
    by_cases hi : i ∈ T
    · exact congrFun he ⟨i,hi⟩
    exact ((Finset.mem_filter.mp hu).2 i hi).symm.trans ((Finset.mem_filter.mp hv).2 i hi)
  simpa using h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
