import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotClasses

/-! # Upper bounds using a label of the secret and an independent matrix -/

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

theorem forced_mono (v : Y) (J A : Panel k)
    (h : ∀ C t, imageOf k C t = v → J C t ≤ A C t) :
    forcedMean k v J ≤ forcedMean k v A := by
  apply Span.mono_E
  intro t
  split
  · exact le_rfl
  next ht => exact Span.mono_E _ fun C ↦ h _ _ (force_image k v t ht C)

theorem class_fixed {I : Type} (a : Secret k → I) (A : Panel k)
    (h : ∀ C t u, a t = a u → A C t = A C u) : mix k (resample k a) A = A := by
  funext C t
  calc
    _ = ∑ u, resample k a t u * A C t := by
      apply Finset.sum_congr rfl
      intro u _
      unfold resample
      split
      next he => rw [h C t u he]
      simp
    _ = _ := by rw [← Finset.sum_mul,resample_row,one_mul]

structure Cover (f : Guess k) (i : Fin D) (A : Panel k) : Prop where
  bounded : ∀ C t, 0 ≤ A C t ∧ A C t ≤ 1
  upper : ∀ C t, imageOf k C t = pivot i → responseAt k f (pivot i) C t ≤ A C t
  labels : ∃ a : Secret k → (Y), ∀ C t u, a t = a u → A C t = A C u

theorem cover_small (F : ∀ j, Guess j) (i : ∀ j, Fin (size j)) (A : ∀ j, Panel j)
    (hc : ∀ j, Cover j (F j) (i j) (A j))
    (ha : negligible (fun j ↦ ENNReal.ofReal (singleMean j (A j)))) :
    negligible (fun j ↦ ENNReal.ofReal (naturalRate j (F j) (pivot (i j)))) := by
  choose a he using fun j ↦ (hc j).labels
  have hd (j : ℕ) : Diffuse j (resample j (a j)) ((1 : Polynomial ℕ).eval j) := by
    apply resample_diffuse
    rw [Polynomial.eval_one,one_mul]
    exact Finset.card_le_univ _
  refine negligible_of_le ?_ (mixed_small 1 A (fun j ↦ (hc j).bounded) ha
    (fun j ↦ pivot (i j)) _ hd)
  intro j
  rw [class_fixed j (a j) (A j) (he j),pivot_sampling]
  exact ENNReal.ofReal_le_ofReal (forced_mono j _ _ _ (hc j).upper)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
