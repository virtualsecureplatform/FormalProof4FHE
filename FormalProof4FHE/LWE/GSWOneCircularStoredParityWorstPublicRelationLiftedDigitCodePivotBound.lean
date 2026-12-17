import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotShift

/-! # Approximate rank of the decoder without the opening predicate -/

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

theorem decoder_bound (f : Guess k) (v : Y) (A : Panel k) (r : ℕ)
    (hr : panelRank k A ≤ r * Fintype.card (Y)) :
    forcedMean k v (responseAt k f v) ≤ (N:ℝ) * (freeRate k f v +
      Real.sqrt ((r:ℝ) * freeRate k f v) + Real.sqrt (powerOf k (responseAt k f v - A))) := by
  let U := panelSpace k A
  let J := responseAt k f v
  have hv : (Module.finrank ℝ U : ℝ) ≤ (r:ℝ) * Q := by
    unfold panelRank at hr
    exact_mod_cast hr
  refine (forced_le_sum k v J (fun C t ↦ (response_range k f v C t).1)).trans ?_
  conv_rhs => lhs; rw [← Fintype.card_fin N, ← Finset.card_univ]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j _
  let T := translated k v J j
  have hp := gap_power k (blank k) (projected k U T) U
    (fun C ↦ (U.orthogonalProjectionOnto (profile k T C)).property)
  have hb : gapOf k (blank k) (projected k U T) ^ 2 ≤ (r:ℝ) * freeRate k f v := by
    refine hp.trans ?_
    refine (mul_le_mul (div_le_div_of_nonneg_right hv (by positivity : 0 ≤ Dcard))
      ((projected_power k T U).trans ((translated_power k v J j).le.trans
        (response_power k f v))) (power_nonneg k _) (by positivity)).trans_eq ?_
    rw [size_identity]
    field_simp
  have he := error_power k T U (translated k v A j) (fun C ↦
    Submodule.subset_span (Set.mem_range_self (f := profile k A) (C - adjust k (blank k) j v)))
  have hc := (gap_unrestricted k (blank k) (remainder k U T)).trans
    (he.trans (translated_power k v (J - A) j).le)
  have hh := add_le_add (Real.le_sqrt_of_sq_le hb) (Real.le_sqrt_of_sq_le hc)
  rw [← gap_split,gapOf,show singleMean k T = freeRate k f v from translated_mean k v J j] at hh
  rw [add_assoc,add_comm (freeRate k f v)]
  exact sub_le_iff_le_add.mp hh

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
