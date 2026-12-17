import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotBound

/-! # A sufficient approximation criterion for fresh circular security -/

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

theorem root_small {g : ℕ → ℝ} (h : negligible (fun j ↦ ENNReal.ofReal (g j))) :
    negligible (fun j ↦ ENNReal.ofReal (Real.sqrt (g j))) := by
  refine SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _) ?_
  refine negligible_of_le ?_ h
  intro j
  rcases le_total 0 (g j) with hj|hj
  · rw [Real.sq_sqrt hj]
  simp [Real.sqrt_eq_zero_of_nonpos hj]

open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem fresh_of_decoder (hl : Hard size) (B P : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j)) (i : ∀ j, Fin (size j)) (A : ∀ j, Panel j)
    (hr : ∀ j, panelRank j (A j) ≤ P.eval j * Fintype.card (Fin (size j) → ZMod (modulus j)))
    (he : negligible (fun j ↦ ENNReal.ofReal (powerOf j
      (responseAt j (F j) (pivot (i j)) - A j)))) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  rw [pivot_equivalent hl B F hf i]
  have h := free_small hl B F hf i
  have hh := negligible_ofReal_add (negligible_ofReal_add h (root_small (scaled P h))) (root_small he)
  let p : Polynomial ℕ := 2 * (Polynomial.X + 1)^5
  refine negligible_of_le ?_ (scaled p hh)
  intro j
  have hn : p.eval j = dimension j := by
    simp [p,dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension,scale]
  rw [hn,pivot_sampling]
  exact ENNReal.ofReal_le_ofReal (decoder_bound j _ _ _ _ (hr j))

theorem circular_of_decoder (hl : Hard size) (i : ∀ j, Fin (size j))
    (approx : ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      ∃ (P : Polynomial ℕ) (A : ∀ j, Panel j),
      (∀ j, panelRank j (A j) ≤ P.eval j * Fintype.card (Fin (size j) → ZMod (modulus j))) ∧
      negligible (fun j ↦ ENNReal.ofReal (powerOf j (responseAt j (F j) (pivot (i j)) - A j)))) :
    Circular := by
  apply (circular_iff_pivot hl i).mpr
  intro B F hf
  obtain ⟨P,A,hr,he⟩ := approx B F hf
  exact (pivot_equivalent hl B F hf i).mp (fresh_of_decoder hl B P F hf i A hr he)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
