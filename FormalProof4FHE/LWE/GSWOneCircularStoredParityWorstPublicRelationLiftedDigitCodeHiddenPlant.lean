import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenHardness

/-! # Sampling the exact kernel load with a known witness -/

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

def plantRow (j : Fin N) (t : Secret k) (C : CType) :=
  restoreRow k (-imageOf k C t) j C

theorem plant_zero (j : Fin N) (t : Secret k) (ht : t j = true) (C : CType) :
    imageOf k (plantRow k j t C) t = 0 := by
  simp [plantRow,restoreRow,image_adjust,ht]

theorem plant_mean (j : Fin N) (t : Secret k) (ht : t j = true) (F : CType → ℝ) :
    (expectation matrices fun C ↦ F (plantRow k j t C)) =
      Q * (expectation matrices fun C ↦ if imageOf k C t = 0 then F C else 0) := by
  let G := fun C : CType ↦ if imageOf k C t = 0 then F C else (0:ℝ)
  have h (C : CType) : ∑ u : Y, G (restoreRow k u j C) = F (plantRow k j t C) := by
    have he (u : Y) : imageOf k C t + u = 0 ↔ u = -imageOf k C t := by
      rw [add_comm,eq_neg_iff_add_eq_zero]
    simp only [G,plantRow,restoreRow,image_adjust,ht,ite_true,he,Finset.sum_ite_eq',
      Finset.mem_univ]
  symm
  calc
    _ = ∑ _u : Y, expectation matrices G := by simp [G]
    _ = ∑ u : Y, expectation matrices (fun C ↦ G (restoreRow k u j C)) :=
      Finset.sum_congr rfl fun u _ ↦ (mean_perm (Equiv.subRight (adjust k (blank k) j u))
        _ G (fun _ ↦ rfl)).symm
    _ = _ := by
      rw [← Span.sum_E matrices (fun u C ↦ G (restoreRow k u j C))]
      simp_rw [h]

noncomputable def plantedRate (p : Plan k) (j : Fin N) (g : MatrixReader k) :=
  expectation secrets fun t ↦ if t j then
    expectation matrices fun C ↦ trialValue k p j g (plantRow k j t C) t
  else 0

theorem load_planted (p : Plan k) (j : Fin N) (g : MatrixReader k) :
    kernelLoad k p j g = plantedRate k p j g := by
  let F := fun t C ↦ if imageOf k C t = 0 then trialValue k p j g C t else (0:ℝ)
  change (expectation matrices fun C ↦ (1/Q) * ∑ t ∈ side k j true, F t C) = _
  rw [expectation_const_mul,matrix_sum k _ F,plantedRate,
    SquaredBias.expectation_uniform_eq_sum_div,← Finset.sum_filter,size_identity k]
  unfold side
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  rw [plant_mean k j t (Finset.mem_filter.mp ht).2 (fun C ↦ trialValue k p j g C t)]
  change (1/Q) * expectation matrices (F t) = Q * expectation matrices (F t) / Q^2
  have hq : 0 < Q := by positivity
  field_simp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
