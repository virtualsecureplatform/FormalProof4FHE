import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenTranslate

/-! # Removing the planted row in the real LWE column game -/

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
local notation "InCol" => (A0 × (Fin N → R))
local notation "realCol" => LearningWithErrors.distr smallLWE
local notation "randCol" => LearningWithErrors.uniformDistr smallLWE

variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k))

theorem hidden_plant_mean (hj : j ∉ T) (t : Secret k) (ht : t j = true) (F : CType → ℝ) :
    hiddenMean k T (fun C ↦ F (plantRow k j t C)) =
      Q * hiddenMean k T (fun C ↦ if imageOf k C t = 0 then F C else 0) := by
  let G := fun C : CType ↦ if imageOf k C t = 0 then F C else (0:ℝ)
  have h (C : CType) : ∑ u : Y, G (restoreRow k u j C) = F (plantRow k j t C) := by
    have he (u : Y) : imageOf k C t + u = 0 ↔ u = -imageOf k C t := by
      rw [add_comm,eq_neg_iff_add_eq_zero]
    simp only [G,plantRow,restoreRow,image_adjust,ht,ite_true,he,Finset.sum_ite_eq',
      Finset.mem_univ]
  rw [← show (fun C ↦ ∑ u : Y, G (restoreRow k u j C)) = (fun C ↦ F (plantRow k j t C))
    from funext h,hidden_sum k T _ (fun u C ↦ G (restoreRow k u j C))]
  simp only [hidden_shift k T j hj,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rfl

noncomputable def hiddenLoad (p : Plan k) (g : MatrixReader k) :=
  hiddenMean k T fun C ↦ (1/Q) * ∑ t ∈ side k j true,
    if imageOf k C t = 0 then trialValue k p j g C t else 0

theorem hidden_factor (a : ℝ) (F : CType → ℝ) :
    hiddenMean k T (fun C ↦ a * F C) = a * hiddenMean k T F := by
  simp only [hiddenMean,expectation_const_mul]

theorem hidden_load_eq (hj : j ∉ T) (p : Plan k) (g : MatrixReader k) :
    hiddenLoad k T j p g = columnRate k T p j g realCol := by
  let F := fun t C ↦ if imageOf k C t = 0 then trialValue k p j g C t else (0:ℝ)
  change hiddenMean k T (fun C ↦ (1/Q) * ∑ t ∈ side k j true, F t C) =
    expectation secrets (fun t ↦ if t j then hiddenMean k T
      (fun C ↦ trialValue k p j g (plantRow k j t C) t) else 0)
  rw [hidden_factor,hidden_sum k T _ F,SquaredBias.expectation_uniform_eq_sum_div,
    ← Finset.sum_filter,size_identity k]
  unfold side
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  rw [hidden_plant_mean k T j hj t (Finset.mem_filter.mp ht).2 (fun C ↦ trialValue k p j g C t)]
  change (1/Q) * hiddenMean k T (F t) = Q * hiddenMean k T (F t) / Q^2
  have hq : 0 < Q := by positivity
  field_simp

noncomputable def solvedMass (p : Plan k) (j : Fin N) (g : MatrixReader k)
    (C : CType) (H : HType) (E : AType) (e : Body k) :=
  ((solvedVectors k p j g C H E e).card : ℝ) / Q

theorem hidden_count (p : Plan k) (g : MatrixReader k) :
    hiddenLoad k T j p g = hiddenMean k T fun C ↦
      expectation ($ᵗ HType) fun H ↦ expectation Z fun E ↦ expectation err fun e ↦
        solvedMass k p j g C H E e := by
  apply congrArg (hiddenMean k T)
  funext C
  unfold solvedMass
  let S := (side k j true).filter fun t ↦ imageOf k C t = 0
  let J := fun (t : Secret k) (H : HType) (E : AType) (e : Body k) ↦
    if g (matrixInput k p j C t H E e) = t then (1:ℝ) else 0
  have he (H E e) : ((solvedVectors k p j g C H E e).card : ℝ) / Q =
      (1/Q) * ∑ t ∈ S, J t H E e := by
    simp only [S,J,← Finset.sum_filter,Finset.filter_filter,Finset.sum_const,
      nsmul_eq_mul,mul_one,one_div,inv_mul_eq_div,solvedVectors]
  simp_rw [he,expectation_const_mul]
  rw [← Finset.sum_filter]
  apply congrArg (fun x : ℝ ↦ (1/Q)*x)
  simp only [trialValue,J,expectation,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro H _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro E _
  rw [Finset.sum_comm]


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
